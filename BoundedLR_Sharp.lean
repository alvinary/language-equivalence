/- (1) sharper context projection   (2) ground only what evaluation can reach.
   Build after BoundedLR.lean and BoundedLR_SCC.lean. -/
import BoundedLR_SCC
namespace BLR

variable {k : Nat} (P : Fin k → Expr k) (input : List Char) (c : Cert P)

/-- Nonterminals `e` may call directly, before consuming input (not transitive). -/
def calls : Expr k → Fin k → Prop
  | .eps, _ => False
  | .chr _, _ => False
  | .nt A, X => X = A
  | .seq a b, X => calls a X ∨ (c.nul a = true ∧ calls b X)
  | .alt a b, X => calls a X ∨ calls b X
  | .star a, X => calls a X
  | .not a, X => calls a X

/-- What `e` can run into from context `C`: paths continue only through UNBOUND nonterminals. -/
inductive Reach (C : Ctx k) (e : Expr k) : Fin k → Prop where
  | here {X} : calls P c e X → Reach C e X
  | step {Y X} : Reach C e Y → C Y = none → calls P c (P Y) X → Reach C e X

open Classical in
noncomputable def cut (C : Ctx k) (A : Fin k) : Ctx k :=
  fun X => if Reach P c C (.nt A) X then C X else none

theorem cut_in {C A X} (h : Reach P c C (.nt A) X) : cut P c C A X = C X := by simp [cut, h]
theorem cut_some {C A X v} (h : cut P c C A X = some v) :
    Reach P c C (.nt A) X ∧ C X = some v := by
  simp only [cut] at h; split at h
  next r => exact ⟨r, h⟩
  next => cases h

theorem reach_sub {C : Ctx k} {e e' : Expr k} (s : ∀ X, calls P c e' X → calls P c e X) {X}
    (h : Reach P c C e' X) : Reach P c C e X := by
  induction h with
  | here h => exact .here (s _ h)
  | step _ n d ih => exact .step ih n d

theorem reach_body {C : Ctx k} {A} (hC : C A = none) {v X}
    (h : Reach P c (set C A v) (P A) X) : Reach P c C (.nt A) X := by
  induction h with
  | here h => exact .step (.here rfl) hC h
  | @step Y X _ n d ih =>
    refine .step ih ?_ d
    simp only [set] at n
    split at n
    · cases n
    · exact n

/-- The result depends only on what `e` can actually run into. -/
theorem dep4 (i : Nat) (C C' : Ctx k) (e : Expr k) (hi : i ≤ input.length)
    (ok : Ok input i C) (no : NullOk P c i C) (ag : ∀ X, Reach P c C e X → C X = C' X) :
    ev P input i C e = ev P input i C' e := by
  rw [ev.eq_def P input i C e, ev.eq_def P input i C' e]
  match e, ag with
  | .eps, _ => rfl
  | .chr _, _ => rfl
  | .nt A, ag =>
    have eA := ag A (.here rfl)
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
        refine ⟨dep4 i (set C A v) (set C' A v) (P A) hi ok' no' (fun X r => ?_),
          body_inR P input i C A hi ok v hQ.1,
          fun e => c.n_nt A (nul_sound P input c i _ _ hi ok' no' e)⟩
        simp only [set]
        split
        · rfl
        · exact ag X (reach_body P c hv r)
  | .seq a b, ag =>
    have ea := dep4 i C C' a hi ok no
      (fun X r => ag X (reach_sub P c (e := .seq a b) (e' := a) (fun _ h => Or.inl h) r))
    dsimp only
    rw [← ea]
    split
    next => rfl
    next j hj =>
      split
      next q =>
        have na := nul_sound P input c i C a hi ok no (q ▸ hj)
        exact dep4 i C C' b hi ok no
          (fun X r => ag X (reach_sub P c (e := .seq a b) (e' := b) (fun _ h => Or.inr ⟨na, h⟩) r))
      next => rfl
  | .alt a b, ag =>
    have ea := dep4 i C C' a hi ok no (fun X r => ag X (reach_sub P c (e := .alt a b) (e' := a) (fun _ h => Or.inl h) r))
    have eb := dep4 i C C' b hi ok no (fun X r => ag X (reach_sub P c (e := .alt a b) (e' := b) (fun _ h => Or.inr h) r))
    dsimp only
    rw [← ea, ← eb]
  | .star a, ag =>
    have ea := dep4 i C C' a hi ok no (fun X r => ag X (reach_sub P c (e := .star a) (e' := a) (fun _ h => h) r))
    dsimp only
    rw [← ea]
  | .not a, ag =>
    have ea := dep4 i C C' a hi ok no (fun X r => ag X (reach_sub P c (e := .not a) (e' := a) (fun _ h => h) r))
    dsimp only
    rw [← ea]
termination_by (input.length - i, free C, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; omega)

/-! ## The theory.  `W e i C` = "this pair is grounded". No level variable h. -/

structure A4 (k : Nat) where
  Val : Expr k → Nat → Ctx k → Res → Prop
  Cur : Fin k → Nat → Ctx k → Res → Prop   -- seeds reached when growing A from D
  Fin : Fin k → Nat → Ctx k → Res → Prop   -- result of that growth

def Good (i : Nat) (C : Ctx k) : Prop := i ≤ input.length ∧ Ok input i C ∧ NullOk P c i C
def Seed (i : Nat) (A : Fin k) (v : Res) : Prop := InR input i v ∧ (v = some i → c.nul (.nt A) = true)

/-- All clauses except uniqueness. -/
structure Fwd (W : Expr k → Nat → Ctx k → Prop) (s : A4 k) : Prop where
  eps : ∀ i C, Good P input c i C → W .eps i C → s.Val .eps i C (some i)
  chr_ok : ∀ ch i C, Good P input c i C → W (.chr ch) i C → input[i]? = some ch →
    s.Val (.chr ch) i C (some (i+1))
  chr_no : ∀ ch i C, Good P input c i C → W (.chr ch) i C → input[i]? ≠ some ch →
    s.Val (.chr ch) i C none
  hit : ∀ A i C v, Good P input c i C → W (.nt A) i C → C A = some v → s.Val (.nt A) i C v
  call : ∀ A i C v, Good P input c i C → W (.nt A) i C → C A = none → InR input i v →
    s.Fin A i (cut P c C A) v → s.Val (.nt A) i C v
  start : ∀ A i C, Good P input c i C → W (.nt A) i C → C A = none →
    s.Cur A i (cut P c C A) none
  grow : ∀ A i C v w, Good P input c i C → W (.nt A) i C → C A = none →
    Seed P input c i A v → Seed P input c i A w → s.Cur A i (cut P c C A) v →
    s.Val (P A) i (set (cut P c C A) A v) w → rk v < rk w → s.Cur A i (cut P c C A) w
  stop : ∀ A i C v w, Good P input c i C → W (.nt A) i C → C A = none →
    Seed P input c i A v → Seed P input c i A w → s.Cur A i (cut P c C A) v →
    s.Val (P A) i (set (cut P c C A) A v) w → ¬ rk v < rk w → s.Fin A i (cut P c C A) v
  seq_no : ∀ a b i C, Good P input c i C → W (.seq a b) i C →
    s.Val a i C none → s.Val (.seq a b) i C none
  seq_same : ∀ a b i C w, Good P input c i C → W (.seq a b) i C → InR input i w →
    s.Val a i C (some i) → s.Val b i C w → s.Val (.seq a b) i C w
  seq_later : ∀ a b i C j w, Good P input c i C → W (.seq a b) i C → i < j → j ≤ input.length →
    InR input i w → s.Val a i C (some j) → s.Val b j empty w → s.Val (.seq a b) i C w
  alt_l : ∀ a b i C j, Good P input c i C → W (.alt a b) i C → InR input i (some j) →
    s.Val a i C (some j) → s.Val (.alt a b) i C (some j)
  alt_r : ∀ a b i C w, Good P input c i C → W (.alt a b) i C → InR input i w →
    s.Val a i C none → s.Val b i C w → s.Val (.alt a b) i C w
  star_no : ∀ a i C, Good P input c i C → W (.star a) i C →
    s.Val a i C none → s.Val (.star a) i C (some i)
  star_eps : ∀ a i C, Good P input c i C → W (.star a) i C →
    s.Val a i C (some i) → s.Val (.star a) i C (some i)
  star_more : ∀ a i C j w, Good P input c i C → W (.star a) i C → i < j → j ≤ input.length →
    InR input i w → s.Val a i C (some j) → s.Val (.star a) j empty w → s.Val (.star a) i C w
  not_ok : ∀ a i C, Good P input c i C → W (.not a) i C →
    s.Val a i C none → s.Val (.not a) i C (some i)
  not_no : ∀ a i C j, Good P input c i C → W (.not a) i C → InR input i (some j) →
    s.Val a i C (some j) → s.Val (.not a) i C none

def Uniq (W : Expr k → Nat → Ctx k → Prop) (s : A4 k) : Prop :=
  ∀ e i C v w, Good P input c i C → W e i C → InR input i v → InR input i w →
    s.Val e i C v → s.Val e i C w → v = w

/-- `W` must contain what the values in `V` lead to. Nothing more is grounded. -/
structure Wanted (W : Expr k → Nat → Ctx k → Prop)
    (V : Expr k → Nat → Ctx k → Res → Prop) : Prop where
  seq : ∀ a b i C, Good P input c i C → W (.seq a b) i C → W a i C
  seq_same : ∀ a b i C, Good P input c i C → W (.seq a b) i C → V a i C (some i) → W b i C
  seq_later : ∀ a b i C j, Good P input c i C → W (.seq a b) i C → V a i C (some j) →
    i < j → j ≤ input.length → W b j empty
  alt : ∀ a b i C, Good P input c i C → W (.alt a b) i C → W a i C
  alt_r : ∀ a b i C, Good P input c i C → W (.alt a b) i C → V a i C none → W b i C
  star : ∀ a i C, Good P input c i C → W (.star a) i C → W a i C
  star_more : ∀ a i C j, Good P input c i C → W (.star a) i C → V a i C (some j) →
    i < j → j ≤ input.length → W (.star a) j empty
  not : ∀ a i C, Good P input c i C → W (.not a) i C → W a i C
  first : ∀ A i C, Good P input c i C → W (.nt A) i C → C A = none →
    W (P A) i (set (cut P c C A) A none)
  next : ∀ A i C v w, Good P input c i C → W (.nt A) i C → C A = none →
    Seed P input c i A v → Seed P input c i A w → W (P A) i (set (cut P c C A) A v) →
    V (P A) i (set (cut P c C A) A v) w → rk v < rk w → W (P A) i (set (cut P c C A) A w)

open Classical in
noncomputable def mu4 (e : Expr k) (C : Ctx k) : Nat :=
  (List.finRange k).countP fun X => decide (Reach P c C e X) && (C X).isNone

open Classical in
theorem mu4_sub {C : Ctx k} {e e' : Expr k} (s : ∀ X, calls P c e' X → calls P c e X) :
    mu4 P c e' C ≤ mu4 P c e C := by
  apply List.countP_mono_left
  intro X _ h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨reach_sub P c s h.1, h.2⟩

open Classical in
theorem mu4_call {C : Ctx k} {A} (hC : C A = none) (v : Res) :
    mu4 P c (P A) (set (cut P c C A) A v) < mu4 P c (.nt A) C := by
  have into : ∀ X, Reach P c (set (cut P c C A) A v) (P A) X → Reach P c C (.nt A) X := by
    intro X h
    induction h with
    | here h => exact .step (.here rfl) hC h
    | @step Y X _ n d ih =>
      refine .step ih ?_ d
      simp only [set] at n
      split at n
      · cases n
      · rwa [cut_in P c ih] at n
  apply countP_lt _ _ A
  · exact List.mem_iff_getElem.mpr ⟨A.val, by simp, by simp [List.finRange]⟩
  · have : Reach P c C (.nt A) A := .here rfl
    simp [this, hC]
  · simp [set]
  · intro y h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    have r := into y h.1
    refine ⟨r, ?_⟩
    have n := h.2
    simp only [set] at n
    split at n
    · cases n
    · rwa [cut_in P c r] at n

theorem no_room {n r : Nat} (a : n + 2 ≤ 0 + r) (b : r ≤ n + 1) : False := by omega

/-- Every assignment satisfying the forward clauses contains the true values,
    provided `W` covers what those of one of them (`m`) lead to. -/
theorem forced4 {W} (T : A4 k → Prop) (F : ∀ t, T t → Fwd P input c W t)
    (m : A4 k) (Tm : T m) (wm : Wanted P input c W m.Val)
    (i : Nat) (C : Ctx k) (e : Expr k) (g : Good P input c i C) (we : W e i C) :
    ∀ t, T t → t.Val e i C (ev P input i C e) := by
  have hi := g.1
  have ok := g.2.1
  have no := g.2.2
  have g0 : ∀ j, j ≤ input.length → Good P input c j (empty : Ctx k) :=
    fun j hj => ⟨hj, ok_empty input j, nullOk_empty P c j⟩
  match e, we with
  | .eps, we => intro t ht; rw [ev.eq_def]; exact (F t ht).eps i C g we
  | .chr ch, we =>
    intro t ht
    rw [ev.eq_def]; dsimp only
    split
    next h => exact (F t ht).chr_ok ch i C g we h
    next h => exact (F t ht).chr_no ch i C g we h
  | .nt A, we =>
    intro t ht
    cases hC : C A with
    | some v =>
      have : ev P input i C (.nt A) = v := by
        rw [ev]; split
        next w hw => rw [hC] at hw; exact (Option.some.inj hw).symm
        next hw => rw [hC] at hw; cases hw
      rw [this]; exact (F t ht).hit A i C v g we hC
    | none =>
      have R := ev_inR P input i C (.nt A) hi ok
      let D := cut P c C A
      have hD : D A = none := by
        show cut P c C A A = none
        rw [cut_in P c (.here rfl)]; exact hC
      have okD : Ok input i D := fun X v h => ok X v (cut_some P c h).2
      have noD : NullOk P c i D := fun X h => no X (cut_some P c h).2
      have same : ev P input i C (.nt A) = ev P input i D (.nt A) :=
        dep4 P input c i C D _ hi ok no fun X r => (cut_in P c r).symm
      have gd : ∀ v, Seed P input c i A v → Good P input c i (set D A v) :=
        fun v s => ⟨hi, ok_set input okD s.1, nullOk_set P c noD s.2⟩
      have step : ∀ v, Seed P input c i A v → Seed P input c i A (ev P input i (set D A v) (P A)) :=
        fun v s => ⟨body_inR P input i D A hi okD v s.1, fun q =>
          c.n_nt A (nul_sound P input c i _ _ hi (gd v s).2.1 (gd v s).2.2 q)⟩
      have body : ∀ v, Seed P input c i A v → W (P A) i (set D A v) →
          ∀ u, T u → u.Val (P A) i (set D A v) (ev P input i (set D A v) (P A)) := by
        intro v s w
        have := mu4_call P c hC v
        exact forced4 T F m Tm wm i (set D A v) (P A) (gd v s) w
      have loop : ∀ n v, input.length + 2 ≤ n + rk v → Seed P input c i A v →
          W (P A) i (set D A v) → (∀ u, T u → u.Cur A i D v) →
          ∀ u, T u → u.Fin A i D (iter (fun v => ev P input i (set D A v) (P A)) v n) := by
        intro n
        induction n with
        | zero => intro v h s _ _; exact (no_room h (rk_le input s.1)).elim
        | succ n ih =>
          intro v h s w cur
          have nx := step v s
          have b := body v s w
          rw [iter]
          split
          next lt =>
            exact ih _ (by omega) nx (wm.next A i C v _ g we hC s nx w (b m Tm) lt)
              (fun u hu => (F u hu).grow A i C v _ g we hC s nx (cur u hu) (b u hu) lt)
          next nlt =>
            exact fun u hu => (F u hu).stop A i C v _ g we hC s nx (cur u hu) (b u hu) nlt
      have eq : ev P input i D (.nt A) =
          iter (fun v => ev P input i (set D A v) (P A)) none (input.length + 2) := by
        rw [ev]; split
        next w hw => rw [hD] at hw; cases hw
        next => rfl
      refine (F t ht).call A i C _ g we hC R ?_
      rw [same, eq]
      exact loop _ none (by omega) ⟨inR_none _ _, fun q => by cases q⟩ (wm.first A i C g we hC)
        (fun u hu => (F u hu).start A i C g we hC) t ht
  | .seq a b, we =>
    intro t ht
    have R := ev_inR P input i C (.seq a b) hi ok
    rw [ev.eq_def] at R ⊢
    dsimp only at R ⊢
    have m1 := mu4_sub P c (C := C) (e := .seq a b) (e' := a) (fun _ h => Or.inl h)
    have va := forced4 T F m Tm wm i C a g (wm.seq a b i C g we)
    have ra := ev_inR P input i C a hi ok
    split
    next h => rw [h] at va; exact (F t ht).seq_no a b i C g we (va t ht)
    next j h =>
      rw [h] at va R
      dsimp only at R
      have rj := ra j h
      split
      next q =>
        rw [if_pos q] at R
        rw [q] at va h
        have na := nul_sound P input c i C a hi ok no h
        have m2 := mu4_sub P c (C := C) (e := .seq a b) (e' := b) (fun _ h => Or.inr ⟨na, h⟩)
        exact (F t ht).seq_same a b i C _ g we R (va t ht)
          (forced4 T F m Tm wm i C b g (wm.seq_same a b i C g we (va m Tm)) t ht)
      next ne =>
        have hij : i < j := by omega
        rw [if_neg ne, dif_pos ⟨hij, rj.2⟩] at R
        rw [dif_pos ⟨hij, rj.2⟩]
        exact (F t ht).seq_later a b i C j _ g we hij rj.2 R (va t ht)
          (forced4 T F m Tm wm j empty b (g0 j rj.2)
            (wm.seq_later a b i C j g we (va m Tm) hij rj.2) t ht)
  | .alt a b, we =>
    intro t ht
    have R := ev_inR P input i C (.alt a b) hi ok
    rw [ev.eq_def] at R ⊢
    dsimp only at R ⊢
    have m1 := mu4_sub P c (C := C) (e := .alt a b) (e' := a) (fun _ h => Or.inl h)
    have m2 := mu4_sub P c (C := C) (e := .alt a b) (e' := b) (fun _ h => Or.inr h)
    have va := forced4 T F m Tm wm i C a g (wm.alt a b i C g we)
    split
    next h =>
      rw [h] at va R
      exact (F t ht).alt_r a b i C _ g we R (va t ht)
        (forced4 T F m Tm wm i C b g (wm.alt_r a b i C g we (va m Tm)) t ht)
    next j h =>
      rw [h] at va R
      exact (F t ht).alt_l a b i C j g we R (va t ht)
  | .star a, we =>
    intro t ht
    have R := ev_inR P input i C (.star a) hi ok
    rw [ev.eq_def] at R ⊢
    dsimp only at R ⊢
    have m1 := mu4_sub P c (C := C) (e := .star a) (e' := a) (fun _ h => h)
    have va := forced4 T F m Tm wm i C a g (wm.star a i C g we)
    have ra := ev_inR P input i C a hi ok
    split
    next h => rw [h] at va; exact (F t ht).star_no a i C g we (va t ht)
    next j h =>
      rw [h] at va R
      dsimp only at R
      have rj := ra j h
      split
      next hj =>
        rw [dif_pos hj] at R
        exact (F t ht).star_more a i C j _ g we hj.1 hj.2 R (va t ht)
          (forced4 T F m Tm wm j empty (.star a) (g0 j hj.2)
            (wm.star_more a i C j g we (va m Tm) hj.1 hj.2) t ht)
      next hj =>
        have q : j = i := by omega
        rw [q] at va; exact (F t ht).star_eps a i C g we (va t ht)
  | .not a, we =>
    intro t ht
    rw [ev.eq_def]; dsimp only
    have m1 := mu4_sub P c (C := C) (e := .not a) (e' := a) (fun _ h => h)
    have va := forced4 T F m Tm wm i C a g (wm.not a i C g we)
    have ra := ev_inR P input i C a hi ok
    split
    next h => rw [h] at va; exact (F t ht).not_ok a i C g we (va t ht)
    next j h => rw [h] at va; exact (F t ht).not_no a i C j g we (h ▸ ra) (va t ht)
termination_by (input.length - i, mu4 P c e C, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; apply Prod.Lex.right' <;> first | assumption | omega)

/-- Main theorem.  `m` only says which pairs are worth grounding; `s` is the solver's model. -/
theorem sharp_iff_paper {W} {s m : A4 k} (S : Fwd P input c W s) (U : Uniq P input c W s)
    (M : Fwd P input c W m) (wm : Wanted P input c W m.Val)
    (e : Expr k) (we : W e 0 empty) (r : Res) (hr : InR input 0 r) :
    s.Val e 0 empty r ↔ D P input (fun _ _ => none) (.ex e 0) r := by
  have g : Good P input c 0 (empty : Ctx k) :=
    ⟨Nat.zero_le _, ok_empty input 0, nullOk_empty P c 0⟩
  have F := forced4 P input c (fun t => t = s ∨ t = m)
    (fun t h => by rcases h with rfl | rfl; exact S; exact M) m (.inr rfl) wm
    0 empty e g we s (.inl rfl)
  have R := ev_inR P input 0 empty e (Nat.zero_le _) (ok_empty input 0)
  rw [paper_iff_ev]
  constructor
  · intro h; exact U e 0 empty _ _ g we hr R h F
  · rintro rfl; exact F

/-! ## A model exists for every `W` -/

def model4 : A4 k :=
  { Val := fun e i C v => v = ev P input i C e
    Cur := fun A i D v => let f := fun v => ev P input i (set D A v) (P A)
      ∃ h, v = nth f h ∧ ∀ n, n < h → rk (nth f n) < rk (nth f (n+1))
    Fin := fun A i D v => D A = none → v = ev P input i D (.nt A) }

theorem model4_sat (W) :
    Fwd P input c W (model4 P input) ∧ Uniq P input c W (model4 P input) := by
  have M := model_sat P input (fun _ : Expr k => True)
  refine ⟨?_, fun e i C v w _ _ _ _ a b => by simp only [model4] at a b; rw [a, b]⟩
  refine
    { eps := fun i C g _ => M.eps i C g.1 g.2.1 trivial
      chr_ok := fun a i C g _ => M.chr_ok a i C g.1 g.2.1 trivial
      chr_no := fun a i C g _ => M.chr_no a i C g.1 g.2.1 trivial
      hit := fun A i C v g _ => M.hit A i C v g.1 g.2.1 trivial
      call := ?call, start := ?start, grow := ?grow, stop := ?stop
      seq_no := fun a b i C g _ => M.seq_no a b i C g.1 g.2.1 trivial
      seq_same := fun a b i C w g _ => M.seq_same a b i C w g.1 g.2.1 trivial
      seq_later := fun a b i C j w g _ => M.seq_later a b i C j w g.1 g.2.1 trivial
      alt_l := fun a b i C j g _ => M.alt_l a b i C j g.1 g.2.1 trivial
      alt_r := fun a b i C w g _ => M.alt_r a b i C w g.1 g.2.1 trivial
      star_no := fun a i C g _ => M.star_no a i C g.1 g.2.1 trivial
      star_eps := fun a i C g _ => M.star_eps a i C g.1 g.2.1 trivial
      star_more := fun a i C j w g _ => M.star_more a i C j w g.1 g.2.1 trivial
      not_ok := fun a i C g _ => M.not_ok a i C g.1 g.2.1 trivial
      not_no := fun a i C j g _ => M.not_no a i C j g.1 g.2.1 trivial }
  case call =>
    intro A i C v g _ hC _ h
    have hD : cut P c C A A = none := by rw [cut_in P c (.here rfl)]; exact hC
    have same : ev P input i C (.nt A) = ev P input i (cut P c C A) (.nt A) :=
      dep4 P input c i C _ _ g.1 g.2.1 g.2.2 fun X r => (cut_in P c r).symm
    exact (h hD).trans same.symm
  case start =>
    intro A i C _ _ _; exact ⟨0, rfl, fun n h => absurd h (Nat.not_lt_zero _)⟩
  case grow =>
    intro A i C v w _ _ _ _ _ ⟨h, e, up⟩ hw lt
    simp only [model4] at hw
    have e1 : w = nth (fun v => ev P input i (set (cut P c C A) A v) (P A)) (h+1) := by
      simp only [nth]; rw [← e]; exact hw
    refine ⟨h+1, e1, fun n hn => ?_⟩
    by_cases q : n < h
    · exact up n q
    · have : n = h := by omega
      subst this; rw [← e, ← e1]; exact lt
  case stop =>
    intro A i C v w g _ _ sv _ ⟨h, e, up⟩ hw nlt hD
    simp only [model4] at hw
    have okD : Ok input i (cut P c C A) := fun X u q => g.2.1 X u (cut_some P c q).2
    have f := body_inR P input i _ A g.1 okD
    obtain ⟨_, en⟩ := iter_nth input f h up
    rw [ev]; split
    next u hu => rw [hD] at hu; cases hu
    next => rw [en, ← e, iter_unfold input f v sv.1, ← hw, if_neg nlt]

#print axioms sharp_iff_paper
#print axioms model4_sat
end BLR
