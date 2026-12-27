/- Reference theory with contexts restricted to one left-recursive component.
   Build: lean BoundedLR.lean -o BoundedLR.olean ; LEAN_PATH=. lean BoundedLR_SCC.lean -/
import BoundedLR
namespace BLR

variable {k : Nat} (P : Fin k → Expr k) (input : List Char)

/-- Static over-approximations: `nul e` = e may match empty;
    `R e X` = e may call X without consuming input first. -/
structure Cert where
  nul : Expr k → Bool
  R : Expr k → Fin k → Bool
  n_eps : nul .eps = true
  n_star : ∀ a, nul (.star a) = true
  n_not : ∀ a, nul (.not a) = true
  n_seq : ∀ a b, nul a = true → nul b = true → nul (.seq a b) = true
  n_altl : ∀ a b, nul a = true → nul (.alt a b) = true
  n_altr : ∀ a b, nul b = true → nul (.alt a b) = true
  n_nt : ∀ A, nul (P A) = true → nul (.nt A) = true
  r_self : ∀ A, R (.nt A) A = true
  r_nt : ∀ A X, R (P A) X = true → R (.nt A) X = true
  r_seql : ∀ a b X, R a X = true → R (.seq a b) X = true
  r_seqr : ∀ a b X, nul a = true → R b X = true → R (.seq a b) X = true
  r_altl : ∀ a b X, R a X = true → R (.alt a b) X = true
  r_altr : ∀ a b X, R b X = true → R (.alt a b) X = true
  r_star : ∀ a X, R a X = true → R (.star a) X = true
  r_not : ∀ a X, R a X = true → R (.not a) X = true
  r_trans : ∀ e Y X, R e Y = true → R (.nt Y) X = true → R e X = true

variable (c : Cert P)

/-- Restrict a context to what `A` can reach. -/
def proj (A : Fin k) (C : Ctx k) : Ctx k := fun X => if c.R (.nt A) X = true then C X else none

def NullOk (i : Nat) (C : Ctx k) : Prop := ∀ A, C A = some (some i) → c.nul (.nt A) = true
/-- All bound nonterminals are mutually left-reachable: one component. -/
def Clique (C : Ctx k) : Prop := ∀ X Y, C X ≠ none → C Y ≠ none → c.R (.nt X) Y = true
def Dom (i : Nat) (C : Ctx k) : Prop := Ok input i C ∧ NullOk P c i C ∧ Clique P c C
/-- Everything bound can reach everything `e` can reach. -/
def Above (e : Expr k) (C : Ctx k) : Prop :=
  ∀ X Y, C X ≠ none → c.R e Y = true → c.R (.nt X) Y = true

theorem nullOk_set {i C A v} (h : NullOk P c i C) (hv : v = some i → c.nul (.nt A) = true) :
    NullOk P c i (set C A v) := by
  intro B e
  simp only [set] at e
  split at e
  next q => subst q; exact hv (Option.some.inj e)
  next => exact h B e

theorem nullOk_proj {i C A} (h : NullOk P c i C) : NullOk P c i (proj P c A C) := by
  intro B e
  simp only [proj] at e
  split at e
  · exact h B e
  · cases e

theorem nullOk_empty (i) : NullOk P c i (empty : Ctx k) := by intro A h; cases h

theorem iter_keep {f : Res → Res} {Q : Res → Prop} (hf : ∀ v, Q v → Q (f v)) :
    ∀ g cur, Q cur → Q (iter f cur g) := by
  intro g
  induction g with
  | zero => intro cur h; exact h
  | succ g ih => intro cur h; simp only [iter]; split; exact ih _ (hf _ h); exact h

/-- Unbound nonterminals that `e` can still reach: the termination measure. -/
def mu (e : Expr k) (C : Ctx k) : Nat :=
  (List.finRange k).countP fun X => c.R e X && (C X).isNone

theorem mu_sub {e e' : Expr k} {C} (h : ∀ X, c.R e' X = true → c.R e X = true) :
    mu P c e' C ≤ mu P c e C := by
  apply List.countP_mono_left
  intro X _ hx
  simp only [Bool.and_eq_true] at hx ⊢
  exact ⟨h X hx.1, hx.2⟩

theorem mu_call {C : Ctx k} {A} (h : C A = none) (v : Res) :
    mu P c (P A) (set (proj P c A C) A v) < mu P c (.nt A) C := by
  apply countP_lt _ _ A
  · exact List.mem_iff_getElem.mpr ⟨A.val, by simp, by simp [List.finRange]⟩
  · simp [c.r_self, h]
  · simp [set]
  · intro y hy
    simp only [Bool.and_eq_true] at hy ⊢
    obtain ⟨r, n⟩ := hy
    have rA := c.r_nt A y r
    refine ⟨rA, ?_⟩
    simp only [set] at n
    split at n
    · cases n
    · simpa [proj, rA] using n

/-- A successful empty match is predicted by `nul`. -/
theorem nul_sound (i : Nat) (C : Ctx k) (e : Expr k) (hi : i ≤ input.length)
    (ok : Ok input i C) (no : NullOk P c i C) (h : ev P input i C e = some i) : c.nul e = true := by
  match e, h with
  | .eps, _ => exact c.n_eps
  | .chr ch, h =>
    rw [ev.eq_def] at h
    dsimp only at h
    split at h
    · simp at h
    · cases h
  | .nt A, h =>
    rw [ev.eq_def] at h
    dsimp only at h
    split at h
    next v hv => subst h; exact no A hv
    next hC =>
      have key : ∀ v, (InR input i v ∧ (v = some i → c.nul (.nt A) = true)) →
          (InR input i (ev P input i (set C A v) (P A)) ∧
            (ev P input i (set C A v) (P A) = some i → c.nul (.nt A) = true)) := by
        intro v hv
        have := free_set hC v
        refine ⟨body_inR P input i C A hi ok v hv.1, fun e => c.n_nt A ?_⟩
        exact nul_sound i (set C A v) (P A) hi (ok_set input ok hv.1) (nullOk_set P c no hv.2) e
      have := iter_keep (Q := fun v => InR input i v ∧ (v = some i → c.nul (.nt A) = true)) key
        (input.length+2) none ⟨inR_none _ _, fun e => by cases e⟩
      exact this.2 h
  | .seq a b, h =>
    rw [ev.eq_def] at h
    dsimp only at h
    split at h
    next => cases h
    next j hj =>
      have rj := ev_inR P input i C a hi ok j hj
      split at h
      next e =>
        exact c.n_seq a b (nul_sound i C a hi ok no (e ▸ hj)) (nul_sound i C b hi ok no h)
      next ne =>
        split at h
        next q =>
          have := ev_inR P input j empty b q.2 (ok_empty input j) i h
          omega
        next => cases h
  | .alt a b, h =>
    rw [ev.eq_def] at h
    dsimp only at h
    split at h
    next => exact c.n_altr a b (nul_sound i C b hi ok no h)
    next j hj => exact c.n_altl a b (nul_sound i C a hi ok no (hj.trans h))
  | .star a, _ => exact c.n_star a
  | .not a, _ => exact c.n_not a
termination_by (input.length - i, free C, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; omega)

/-- `ev` only looks at the entries of nonterminals that `e` can left-reach. -/
theorem dep (i : Nat) (C C' : Ctx k) (e : Expr k) (hi : i ≤ input.length)
    (ok : Ok input i C) (no : NullOk P c i C) (ag : ∀ X, c.R e X = true → C X = C' X) :
    ev P input i C e = ev P input i C' e := by
  rw [ev.eq_def P input i C e, ev.eq_def P input i C' e]
  match e, ag with
  | .eps, _ => rfl
  | .chr ch, _ => rfl
  | .nt A, ag =>
    have eA := ag A (c.r_self A)
    dsimp only
    split
    next v hv =>
      split
      next w hw => rw [← eA, hv] at hw; exact Option.some.inj hw
      next hw => rw [← eA, hv] at hw; cases hw
    next hv =>
      split
      next w hw => rw [← eA, hv] at hw; cases hw
      next =>
        have q : ∀ (f g : Res → Res) (Q : Res → Prop), (∀ v, Q v → f v = g v ∧ Q (f v)) →
            ∀ n cur, Q cur → iter f cur n = iter g cur n := by
          intro f g Q h n
          induction n with
          | zero => intro cur _; rfl
          | succ n ih =>
            intro cur hc
            obtain ⟨e1, qn⟩ := h cur hc
            simp only [iter, ← e1]
            split
            · exact ih _ qn
            · rfl
        refine q _ _ (fun v => InR input i v ∧ (v = some i → c.nul (.nt A) = true))
          (fun v hQ => ?_) _ _ ⟨inR_none _ _, fun e => by cases e⟩
        have := free_set hv v
        have ok' := ok_set input ok (A := A) hQ.1
        have no' := nullOk_set P c no (A := A) hQ.2
        refine ⟨dep i (set C A v) (set C' A v) (P A) hi ok' no' (fun X r => ?_),
          body_inR P input i C A hi ok v hQ.1,
          fun e => c.n_nt A (nul_sound P input c i _ _ hi ok' no' e)⟩
        simp only [set]
        split
        · rfl
        · exact ag X (c.r_nt A X r)
  | .seq a b, ag =>
    have ea := dep i C C' a hi ok no (fun X r => ag X (c.r_seql a b X r))
    dsimp only
    rw [← ea]
    split
    next => rfl
    next j hj =>
      split
      next q =>
        have na := nul_sound P input c i C a hi ok no (q ▸ hj)
        exact dep i C C' b hi ok no (fun X r => ag X (c.r_seqr a b X na r))
      next => rfl
  | .alt a b, ag =>
    have ea := dep i C C' a hi ok no (fun X r => ag X (c.r_altl a b X r))
    have eb := dep i C C' b hi ok no (fun X r => ag X (c.r_altr a b X r))
    dsimp only
    rw [← ea, ← eb]
  | .star a, ag =>
    have ea := dep i C C' a hi ok no (fun X r => ag X (c.r_star a X r))
    dsimp only
    rw [← ea]
  | .not a, ag =>
    have ea := dep i C C' a hi ok no (fun X r => ag X (c.r_not a X r))
    dsimp only
    rw [← ea]
termination_by (input.length - i, free C, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; omega)

theorem proj_eq (i C A) (hi : i ≤ input.length) (ok : Ok input i C) (no : NullOk P c i C) :
    ev P input i C (.nt A) = ev P input i (proj P c A C) (.nt A) :=
  dep P input c i C _ _ hi ok no fun X r => by simp [proj, r]

/-! ## The restricted theory: contexts range over `Dom` only -/

structure Sat2 (S : Expr k → Prop) (s : Asg k) : Prop where
  eps : ∀ i C, i ≤ input.length → Dom P input c i C → S .eps → s.Val .eps i C (some i)
  chr_ok : ∀ ch i C, i ≤ input.length → Dom P input c i C → S (.chr ch) →
    input[i]? = some ch → s.Val (.chr ch) i C (some (i+1))
  chr_no : ∀ ch i C, i ≤ input.length → Dom P input c i C → S (.chr ch) →
    input[i]? ≠ some ch → s.Val (.chr ch) i C none
  hit : ∀ A i C v, i ≤ input.length → Dom P input c i C → S (.nt A) → C A = some v →
    s.Val (.nt A) i C v
  lift : ∀ A i C v, i ≤ input.length → Dom P input c i C → S (.nt A) → C A = none →
    InR input i v → s.Val (.nt A) i (proj P c A C) v → s.Val (.nt A) i C v
  start : ∀ A i C, i ≤ input.length → Dom P input c i C → S (.nt A) → C A = none →
    proj P c A C = C → s.Cur A i C 0 none
  grow : ∀ A i C h v w, i ≤ input.length → Dom P input c i C → S (.nt A) → C A = none →
    proj P c A C = C → Dom P input c i (set C A v) →
    h < input.length + 2 → InR input i v → InR input i w →
    s.Cur A i C h v → s.Val (P A) i (set C A v) w → rk v < rk w → s.Cur A i C (h+1) w
  stop : ∀ A i C h v w, i ≤ input.length → Dom P input c i C → S (.nt A) → C A = none →
    proj P c A C = C → Dom P input c i (set C A v) →
    h ≤ input.length + 2 → InR input i v → InR input i w →
    s.Cur A i C h v → s.Val (P A) i (set C A v) w → ¬ rk v < rk w → s.Val (.nt A) i C v
  seq_no : ∀ a b i C, i ≤ input.length → Dom P input c i C → S (.seq a b) →
    s.Val a i C none → s.Val (.seq a b) i C none
  seq_same : ∀ a b i C w, i ≤ input.length → Dom P input c i C → S (.seq a b) →
    InR input i w → s.Val a i C (some i) → s.Val b i C w → s.Val (.seq a b) i C w
  seq_later : ∀ a b i C j w, i ≤ input.length → Dom P input c i C → S (.seq a b) →
    i < j → j ≤ input.length → InR input i w →
    s.Val a i C (some j) → s.Val b j empty w → s.Val (.seq a b) i C w
  alt_l : ∀ a b i C j, i ≤ input.length → Dom P input c i C → S (.alt a b) →
    InR input i (some j) → s.Val a i C (some j) → s.Val (.alt a b) i C (some j)
  alt_r : ∀ a b i C w, i ≤ input.length → Dom P input c i C → S (.alt a b) →
    InR input i w → s.Val a i C none → s.Val b i C w → s.Val (.alt a b) i C w
  star_no : ∀ a i C, i ≤ input.length → Dom P input c i C → S (.star a) →
    s.Val a i C none → s.Val (.star a) i C (some i)
  star_eps : ∀ a i C, i ≤ input.length → Dom P input c i C → S (.star a) →
    s.Val a i C (some i) → s.Val (.star a) i C (some i)
  star_more : ∀ a i C j w, i ≤ input.length → Dom P input c i C → S (.star a) →
    i < j → j ≤ input.length → InR input i w →
    s.Val a i C (some j) → s.Val (.star a) j empty w → s.Val (.star a) i C w
  not_ok : ∀ a i C, i ≤ input.length → Dom P input c i C → S (.not a) →
    s.Val a i C none → s.Val (.not a) i C (some i)
  not_no : ∀ a i C j, i ≤ input.length → Dom P input c i C → S (.not a) →
    InR input i (some j) → s.Val a i C (some j) → s.Val (.not a) i C none
  uniq : ∀ e i C v w, i ≤ input.length → Dom P input c i C → S e → InR input i v →
    InR input i w → s.Val e i C v → s.Val e i C w → v = w

theorem dom_empty (i) : Dom P input c i (empty : Ctx k) :=
  ⟨ok_empty input i, nullOk_empty P c i, fun _ _ h => absurd rfl h⟩
theorem above_empty (e) : Above P c e (empty : Ctx k) := fun _ _ h => absurd rfl h
theorem above_sub {e e' : Expr k} {C} (a : Above P c e C)
    (h : ∀ X, c.R e' X = true → c.R e X = true) : Above P c e' C :=
  fun X Y b r => a X Y b (h Y r)

theorem forced2 {S} (cl : Closed P S) {s} (M : Sat2 P input c S s)
    (i : Nat) (C : Ctx k) (e : Expr k) (hi : i ≤ input.length) (dm : Dom P input c i C)
    (ab : Above P c e C) (he : S e) : s.Val e i C (ev P input i C e) := by
  have ok := dm.1
  have no := dm.2.1
  match e, he, ab with
  | .eps, he, _ => rw [ev.eq_def]; exact M.eps i C hi dm he
  | .chr ch, he, _ =>
    rw [ev.eq_def]; dsimp only
    split
    next h => exact M.chr_ok ch i C hi dm he h
    next h => exact M.chr_no ch i C hi dm he h
  | .nt A, he, ab =>
    cases hC : C A with
    | some v =>
      have : ev P input i C (.nt A) = v := by
        rw [ev]; split
        next w hw => rw [hC] at hw; exact (Option.some.inj hw).symm
        next hw => rw [hC] at hw; cases hw
      rw [this]; exact M.hit A i C v hi dm he hC
    | none =>
      have R := ev_inR P input i C (.nt A) hi ok
      rw [proj_eq P input c i C A hi ok no] at R ⊢
      refine M.lift A i C _ hi dm he hC R ?_
      let E := proj P c A C
      have hE : E A = none := by simp [E, proj, hC]
      have own : proj P c A E = E := by
        funext X; simp only [E, proj]; split <;> rfl
      have mem : ∀ X, E X ≠ none → C X ≠ none ∧ c.R (.nt A) X = true := by
        intro X h
        simp only [E, proj] at h
        split at h
        next r => exact ⟨h, r⟩
        next => exact absurd rfl h
      have okE : Ok input i E := by
        intro X v h
        simp only [E, proj] at h
        split at h
        · exact ok X v h
        · cases h
      have noE : NullOk P c i E := nullOk_proj P c no
      have domE : Dom P input c i E :=
        ⟨okE, noE, fun X Y a b => dm.2.2 X Y (mem X a).1 (mem Y b).1⟩
      let Q := fun v => InR input i v ∧ (v = some i → c.nul (.nt A) = true)
      have dom' : ∀ v, Q v → Dom P input c i (set E A v) := by
        intro v hv
        refine ⟨ok_set input okE hv.1, nullOk_set P c noE hv.2, fun X Y a b => ?_⟩
        by_cases x : X = A
        · subst x
          by_cases y : Y = X
          · rw [y]; exact c.r_self X
          · exact (mem Y (by simpa [set, y] using b)).2
        · have mx := mem X (by simpa [set, x] using a)
          have xa := ab X A mx.1 (c.r_self A)
          by_cases y : Y = A
          · rw [y]; exact xa
          · exact c.r_trans _ A Y xa (mem Y (by simpa [set, y] using b)).2
      have ab' : ∀ v, Above P c (P A) (set E A v) := by
        intro v X Y a r
        have rA := c.r_nt A Y r
        by_cases x : X = A
        · rw [x]; exact rA
        · have mx := mem X (by simpa [set, x] using a)
          exact c.r_trans _ A Y (ab X A mx.1 (c.r_self A)) rA
      have body : ∀ v, Q v → s.Val (P A) i (set E A v) (ev P input i (set E A v) (P A)) := by
        intro v hv
        have := mu_call P c hC v
        exact forced2 cl M i (set E A v) (P A) hi (dom' v hv) (ab' v) (cl.nt A he)
      have step : ∀ v, Q v → Q (ev P input i (set E A v) (P A)) := by
        intro v hv
        refine ⟨body_inR P input i E A hi okE v hv.1, fun q => c.n_nt A ?_⟩
        exact nul_sound P input c i _ _ hi (dom' v hv).1 (dom' v hv).2.1 q
      have loop : ∀ g l v, l + g = input.length + 2 → Q v → l ≤ rk v → s.Cur A i E l v →
          s.Val (.nt A) i E (iter (fun v => ev P input i (set E A v) (P A)) v g) := by
        intro g
        induction g with
        | zero =>
          intro l v hl hv hr _
          have := rk_le input hv.1
          omega
        | succ g ih =>
          intro l v hl hv hr cur
          have nx := step v hv
          rw [iter]
          split
          next lt =>
            exact ih (l+1) _ (by omega) nx (by omega)
              (M.grow A i E l v _ hi domE he hE own (dom' v hv) (by omega) hv.1 nx.1 cur
                (body v hv) lt)
          next nlt =>
            exact M.stop A i E l v _ hi domE he hE own (dom' v hv) (by omega) hv.1 nx.1 cur
              (body v hv) nlt
      have eq : ev P input i E (.nt A) =
          iter (fun v => ev P input i (set E A v) (P A)) none (input.length + 2) := by
        rw [ev]; split
        next w hw => rw [hE] at hw; cases hw
        next => rfl
      rw [eq]
      exact loop _ 0 none (by omega) ⟨inR_none _ _, fun q => by cases q⟩ (Nat.zero_le _)
        (M.start A i E hi domE he hE own)
  | .seq a b, he, ab =>
    have R := ev_inR P input i C (.seq a b) hi ok
    rw [ev.eq_def] at R ⊢
    dsimp only at R ⊢
    have m1 := mu_sub P c (C := C) (c.r_seql a b)
    have va := forced2 cl M i C a hi dm (above_sub P c ab (c.r_seql a b)) (cl.seq a b he).1
    have ra := ev_inR P input i C a hi ok
    split
    next h => rw [h] at va; exact M.seq_no a b i C hi dm he va
    next j h =>
      rw [h] at va R
      dsimp only at R
      have rj := ra j h
      split
      next q =>
        rw [if_pos q] at R
        rw [q] at va h
        have na := nul_sound P input c i C a hi ok no h
        have m2 := mu_sub P c (C := C) (fun X => c.r_seqr a b X na)
        exact M.seq_same a b i C _ hi dm he R va
          (forced2 cl M i C b hi dm (above_sub P c ab (fun X => c.r_seqr a b X na)) (cl.seq a b he).2)
      next ne =>
        have hij : i < j := by omega
        rw [if_neg ne, dif_pos ⟨hij, rj.2⟩] at R
        rw [dif_pos ⟨hij, rj.2⟩]
        exact M.seq_later a b i C j _ hi dm he hij rj.2 R va
          (forced2 cl M j empty b rj.2 (dom_empty P input c j) (above_empty P c b) (cl.seq a b he).2)
  | .alt a b, he, ab =>
    have R := ev_inR P input i C (.alt a b) hi ok
    rw [ev.eq_def] at R ⊢
    dsimp only at R ⊢
    have m1 := mu_sub P c (C := C) (c.r_altl a b)
    have m2 := mu_sub P c (C := C) (c.r_altr a b)
    have va := forced2 cl M i C a hi dm (above_sub P c ab (c.r_altl a b)) (cl.alt a b he).1
    split
    next h =>
      rw [h] at va R
      exact M.alt_r a b i C _ hi dm he R va
        (forced2 cl M i C b hi dm (above_sub P c ab (c.r_altr a b)) (cl.alt a b he).2)
    next j h =>
      rw [h] at va R
      exact M.alt_l a b i C j hi dm he R va
  | .star a, he, ab =>
    have R := ev_inR P input i C (.star a) hi ok
    rw [ev.eq_def] at R ⊢
    dsimp only at R ⊢
    have m1 := mu_sub P c (C := C) (c.r_star a)
    have va := forced2 cl M i C a hi dm (above_sub P c ab (c.r_star a)) (cl.star a he)
    have ra := ev_inR P input i C a hi ok
    split
    next h => rw [h] at va; exact M.star_no a i C hi dm he va
    next j h =>
      rw [h] at va R
      dsimp only at R
      have rj := ra j h
      split
      next hj =>
        rw [dif_pos hj] at R
        exact M.star_more a i C j _ hi dm he hj.1 hj.2 R va
          (forced2 cl M j empty (.star a) hj.2 (dom_empty P input c j) (above_empty P c _) he)
      next hj =>
        have q : j = i := by omega
        rw [q] at va; exact M.star_eps a i C hi dm he va
  | .not a, he, ab =>
    rw [ev.eq_def]; dsimp only
    have m1 := mu_sub P c (C := C) (c.r_not a)
    have va := forced2 cl M i C a hi dm (above_sub P c ab (c.r_not a)) (cl.not a he)
    have ra := ev_inR P input i C a hi ok
    split
    next h => rw [h] at va; exact M.not_ok a i C hi dm he va
    next j h => rw [h] at va; exact M.not_no a i C j hi dm he (h ▸ ra) va
termination_by (input.length - i, mu P c e C, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; apply Prod.Lex.right' <;> first | assumption | omega)

theorem model_sat2 (S) : Sat2 P input c S (model P input) := by
  have M := model_sat P input S
  exact
    { eps := fun i C hi d => M.eps i C hi d.1
      chr_ok := fun a i C hi d => M.chr_ok a i C hi d.1
      chr_no := fun a i C hi d => M.chr_no a i C hi d.1
      hit := fun A i C v hi d => M.hit A i C v hi d.1
      lift := fun A i C v hi d _ _ _ h => h.trans (proj_eq P input c i C A hi d.1 d.2.1).symm
      start := fun A i C hi d s h _ => M.start A i C hi d.1 s h
      grow := fun A i C h v w hi d s n _ _ => M.grow A i C h v w hi d.1 s n
      stop := fun A i C h v w hi d s n _ _ => M.stop A i C h v w hi d.1 s n
      seq_no := fun a b i C hi d => M.seq_no a b i C hi d.1
      seq_same := fun a b i C w hi d => M.seq_same a b i C w hi d.1
      seq_later := fun a b i C j w hi d => M.seq_later a b i C j w hi d.1
      alt_l := fun a b i C j hi d => M.alt_l a b i C j hi d.1
      alt_r := fun a b i C w hi d => M.alt_r a b i C w hi d.1
      star_no := fun a i C hi d => M.star_no a i C hi d.1
      star_eps := fun a i C hi d => M.star_eps a i C hi d.1
      star_more := fun a i C j w hi d => M.star_more a i C j w hi d.1
      not_ok := fun a i C hi d => M.not_ok a i C hi d.1
      not_no := fun a i C j hi d => M.not_no a i C j hi d.1
      uniq := fun e i C v w hi d => M.uniq e i C v w hi d.1 }

theorem theory2_iff_paper {S} (cl : Closed P S) {s} (M : Sat2 P input c S s)
    (e : Expr k) (he : S e) (r : Res) (hr : InR input 0 r) :
    s.Val e 0 empty r ↔ D P input (fun _ _ => none) (.ex e 0) r := by
  have F := forced2 P input c cl M 0 empty e (Nat.zero_le _) (dom_empty P input c 0)
    (above_empty P c e) he
  have R := ev_inR P input 0 empty e (Nat.zero_le _) (ok_empty input 0)
  rw [paper_iff_ev]
  constructor
  · intro h
    exact M.uniq e 0 empty _ _ (Nat.zero_le _) (dom_empty P input c 0) he hr R h F
  · rintro rfl; exact F

#print axioms theory2_iff_paper
#print axioms model_sat2
end BLR
