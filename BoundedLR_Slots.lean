/- Contexts as unknowns held in K+1 slots per position.
   Sound for EVERY K; satisfiable when the slots cover the contexts that arise.
   Build after BoundedLR.lean and BoundedLR_SCC.lean. -/
import BoundedLR_SCC
namespace BLR

variable {k : Nat} (P : Fin k → Expr k) (input : List Char) (c : Cert P) (K : Nat)

structure SAsg (k K : Nat) where
  Val  : Expr k → Nat → Fin (K+1) → Res → Prop             -- e, i, slot
  Seed : Nat → Fin (K+1) → Fin k → Option Res → Prop       -- slot contents; none = free
  Cur  : Nat → Fin (K+1) → Fin k → Res → Prop              -- seeds reached (no level h)
  Lad  : Nat → Fin (K+1) → Fin k → Res → Fin (K+1) → Prop  -- "child slot is <= t"
  Kid  : Nat → Fin (K+1) → Fin k → Res → Fin (K+1) → Prop  -- "child slot is t"
  Dem  : Expr k → Nat → Fin (K+1) → Prop                   -- e must be evaluated here

/-- Slot 0 is the empty context; `e0` is the expression being parsed. -/
structure Sat3 (S : Expr k → Prop) (e0 : Expr k) (s : SAsg k K) : Prop where
  root : s.Dem e0 0 0
  dem_call : ∀ A i p v t, i ≤ input.length → InR input i v → s.Dem (.nt A) i p →
    s.Seed i p A none → s.Cur i p A v → s.Kid i p A v t → s.Dem (P A) i t
  dem_seq : ∀ a b i p, i ≤ input.length → s.Dem (.seq a b) i p → s.Dem a i p
  dem_seq_same : ∀ a b i p, i ≤ input.length → s.Dem (.seq a b) i p →
    s.Val a i p (some i) → s.Dem b i p
  dem_seq_later : ∀ a b i p j, i ≤ input.length → i < j → j ≤ input.length →
    s.Dem (.seq a b) i p → s.Val a i p (some j) → s.Dem b j 0
  dem_alt : ∀ a b i p, i ≤ input.length → s.Dem (.alt a b) i p → s.Dem a i p
  dem_alt_r : ∀ a b i p, i ≤ input.length → s.Dem (.alt a b) i p →
    s.Val a i p none → s.Dem b i p
  dem_star : ∀ a i p, i ≤ input.length → s.Dem (.star a) i p → s.Dem a i p
  dem_star_more : ∀ a i p j, i ≤ input.length → i < j → j ≤ input.length →
    s.Dem (.star a) i p → s.Val a i p (some j) → s.Dem (.star a) j 0
  dem_not : ∀ a i p, i ≤ input.length → s.Dem (.not a) i p → s.Dem a i p
  empty0 : ∀ i X, i ≤ input.length → s.Seed i 0 X none
  seed_uniq : ∀ i p X u u', i ≤ input.length → s.Seed i p X u → s.Seed i p X u' → u = u'
  start : ∀ A i p, i ≤ input.length → S (.nt A) → s.Dem (.nt A) i p →
    s.Seed i p A none → s.Cur i p A none
  need : ∀ A i p v, i ≤ input.length → S (.nt A) → InR input i v →
    s.Seed i p A none → s.Cur i p A v → s.Lad i p A v (Fin.last K)
  lad_up : ∀ A i p v (t t' : Fin (K+1)), i ≤ input.length → t'.val = t.val + 1 →
    s.Lad i p A v t → s.Lad i p A v t'
  kid0 : ∀ A i p v, i ≤ input.length → s.Lad i p A v 0 → s.Kid i p A v 0
  kid : ∀ A i p v (t t' : Fin (K+1)), i ≤ input.length → t'.val = t.val + 1 →
    s.Lad i p A v t' → ¬ s.Lad i p A v t → s.Kid i p A v t'
  kid_self : ∀ A i p v t, i ≤ input.length → InR input i v → s.Kid i p A v t →
    s.Seed i t A (some v)
  kid_keep : ∀ A X i p v t u, i ≤ input.length → c.R (.nt A) X = true → X ≠ A →
    s.Kid i p A v t → s.Seed i p X u → s.Seed i t X u
  kid_drop : ∀ A X i p v t, i ≤ input.length → c.R (.nt A) X = false →
    s.Kid i p A v t → s.Seed i t X none
  grow : ∀ A i p t v w, i ≤ input.length → S (.nt A) → InR input i v → InR input i w →
    s.Seed i p A none → s.Cur i p A v → s.Kid i p A v t → s.Val (P A) i t w → rk v < rk w →
    s.Cur i p A w
  stop : ∀ A i p t v w, i ≤ input.length → S (.nt A) → InR input i v → InR input i w →
    s.Seed i p A none → s.Cur i p A v → s.Kid i p A v t → s.Val (P A) i t w → ¬ rk v < rk w →
    s.Val (.nt A) i p v
  hit : ∀ A i p v, i ≤ input.length → S (.nt A) → InR input i v → s.Seed i p A (some v) →
    s.Val (.nt A) i p v
  eps : ∀ i p, i ≤ input.length → S .eps → s.Val .eps i p (some i)
  chr_ok : ∀ ch i p, i ≤ input.length → S (.chr ch) → input[i]? = some ch →
    s.Val (.chr ch) i p (some (i+1))
  chr_no : ∀ ch i p, i ≤ input.length → S (.chr ch) → input[i]? ≠ some ch →
    s.Val (.chr ch) i p none
  seq_no : ∀ a b i p, i ≤ input.length → S (.seq a b) →
    s.Val a i p none → s.Val (.seq a b) i p none
  seq_same : ∀ a b i p w, i ≤ input.length → S (.seq a b) → InR input i w →
    s.Val a i p (some i) → s.Val b i p w → s.Val (.seq a b) i p w
  seq_later : ∀ a b i p j w, i ≤ input.length → S (.seq a b) → i < j → j ≤ input.length →
    InR input i w → s.Val a i p (some j) → s.Val b j 0 w → s.Val (.seq a b) i p w
  alt_l : ∀ a b i p j, i ≤ input.length → S (.alt a b) → InR input i (some j) →
    s.Val a i p (some j) → s.Val (.alt a b) i p (some j)
  alt_r : ∀ a b i p w, i ≤ input.length → S (.alt a b) → InR input i w →
    s.Val a i p none → s.Val b i p w → s.Val (.alt a b) i p w
  star_no : ∀ a i p, i ≤ input.length → S (.star a) →
    s.Val a i p none → s.Val (.star a) i p (some i)
  star_eps : ∀ a i p, i ≤ input.length → S (.star a) →
    s.Val a i p (some i) → s.Val (.star a) i p (some i)
  star_more : ∀ a i p j w, i ≤ input.length → S (.star a) → i < j → j ≤ input.length →
    InR input i w → s.Val a i p (some j) → s.Val (.star a) j 0 w → s.Val (.star a) i p w
  not_ok : ∀ a i p, i ≤ input.length → S (.not a) →
    s.Val a i p none → s.Val (.not a) i p (some i)
  not_no : ∀ a i p j, i ≤ input.length → S (.not a) → InR input i (some j) →
    s.Val a i p (some j) → s.Val (.not a) i p none
  uniq : ∀ e i p v w, i ≤ input.length → S e → InR input i v → InR input i w →
    s.Val e i p v → s.Val e i p w → v = w

/-! ## Soundness, for every K -/

theorem forced3 {S e0} (cl : Closed P S) {s : SAsg k K} (M : Sat3 P input c K S e0 s)
    (i : Nat) (C : Ctx k) (e : Expr k) (p : Fin (K+1)) (hi : i ≤ input.length)
    (ok : Ok input i C) (no : NullOk P c i C) (rep : ∀ X, s.Seed i p X (C X)) (he : S e) (dm : s.Dem e i p) :
    s.Val e i p (ev P input i C e) := by
  have rep0 : ∀ j, j ≤ input.length → ∀ X, s.Seed j 0 X ((empty : Ctx k) X) :=
    fun j hj X => M.empty0 j X hj
  match e, he with
  | .eps, he => rw [ev.eq_def]; exact M.eps i p hi he
  | .chr ch, he =>
    rw [ev.eq_def]; dsimp only
    split
    next h => exact M.chr_ok ch i p hi he h
    next h => exact M.chr_no ch i p hi he h
  | .nt A, he =>
    cases hC : C A with
    | some v =>
      have : ev P input i C (.nt A) = v := by
        rw [ev]; split
        next w hw => rw [hC] at hw; exact (Option.some.inj hw).symm
        next hw => rw [hC] at hw; cases hw
      rw [this]
      exact M.hit A i p v hi he (ok A v hC) (hC ▸ rep A)
    | none =>
      rw [proj_eq P input c i C A hi ok no]
      let E := proj P c A C
      have hE : E A = none := by simp [E, proj, hC]
      have okE : Ok input i E := by
        intro X v h
        simp only [E, proj] at h
        split at h
        · exact ok X v h
        · cases h
      have noE : NullOk P c i E := nullOk_proj P c no
      let Q := fun v => InR input i v ∧ (v = some i → c.nul (.nt A) = true)
      have pA : s.Seed i p A none := hC ▸ rep A
      -- the ladder yields a child slot, and the clauses fix its contents
      have child : ∀ v, InR input i v → s.Cur i p A v → ∃ t, s.Kid i p A v t := by
        intro v hv cur
        have last := M.need A i p v hi he hv pA cur
        have find : ∀ n (h : n < K+1), s.Lad i p A v ⟨n, h⟩ → ∃ t, s.Kid i p A v t := by
          intro n
          induction n with
          | zero => intro _ l; exact ⟨0, M.kid0 A i p v hi l⟩
          | succ n ih =>
            intro h l
            by_cases q : s.Lad i p A v ⟨n, by omega⟩
            · exact ih (by omega) q
            · exact ⟨_, M.kid A i p v ⟨n, by omega⟩ ⟨n+1, h⟩ hi rfl l q⟩
        exact find K (by omega) last
      have content : ∀ v t, Q v → s.Kid i p A v t → ∀ X, s.Seed i t X (set E A v X) := by
        intro v t hv kd X
        simp only [set]
        split
        next q => rw [q]; exact M.kid_self A i p v t hi hv.1 kd
        next q =>
          simp only [E, proj]
          split
          next r => exact M.kid_keep A X i p v t _ hi r q kd (rep X)
          next r => exact M.kid_drop A X i p v t hi (by simpa using r) kd
      have okv : ∀ v, Q v → Ok input i (set E A v) := fun v hv => ok_set input okE hv.1
      have nov : ∀ v, Q v → NullOk P c i (set E A v) := fun v hv => nullOk_set P c noE hv.2
      have body : ∀ v t, Q v → s.Kid i p A v t → s.Cur i p A v →
          s.Val (P A) i t (ev P input i (set E A v) (P A)) := by
        intro v t hv kd
        have := mu_call P c hC v
        exact fun cur => forced3 cl M i (set E A v) (P A) t hi (okv v hv) (nov v hv)
          (content v t hv kd) (cl.nt A he) (M.dem_call A i p v t hi hv.1 dm pA cur kd)
      have step : ∀ v, Q v → Q (ev P input i (set E A v) (P A)) := by
        intro v hv
        refine ⟨body_inR P input i E A hi okE v hv.1, fun q => c.n_nt A ?_⟩
        exact nul_sound P input c i _ _ hi (okv v hv) (nov v hv) q
      have loop : ∀ g v, input.length + 2 ≤ g + rk v → Q v → s.Cur i p A v →
          s.Val (.nt A) i p (iter (fun v => ev P input i (set E A v) (P A)) v g) := by
        intro g
        induction g with
        | zero => intro v hg hv _; have := rk_le input hv.1; omega
        | succ g ih =>
          intro v hg hv cur
          obtain ⟨t, kd⟩ := child v hv.1 cur
          have nx := step v hv
          rw [iter]
          split
          next lt =>
            exact ih _ (by omega) nx
              (M.grow A i p t v _ hi he hv.1 nx.1 pA cur kd (body v t hv kd cur) lt)
          next nlt => exact M.stop A i p t v _ hi he hv.1 nx.1 pA cur kd (body v t hv kd cur) nlt
      have eq : ev P input i E (.nt A) =
          iter (fun v => ev P input i (set E A v) (P A)) none (input.length + 2) := by
        rw [ev]; split
        next w hw => rw [hE] at hw; cases hw
        next => rfl
      rw [eq]
      exact loop _ none (by omega) ⟨inR_none _ _, fun q => by cases q⟩ (M.start A i p hi he dm pA)
  | .seq a b, he =>
    have R := ev_inR P input i C (.seq a b) hi ok
    rw [ev.eq_def] at R ⊢
    dsimp only at R ⊢
    have m1 := mu_sub P c (C := C) (c.r_seql a b)
    have va := forced3 cl M i C a p hi ok no rep (cl.seq a b he).1 (M.dem_seq a b i p hi dm)
    have ra := ev_inR P input i C a hi ok
    split
    next h => rw [h] at va; exact M.seq_no a b i p hi he va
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
        exact M.seq_same a b i p _ hi he R va
          (forced3 cl M i C b p hi ok no rep (cl.seq a b he).2 (M.dem_seq_same a b i p hi dm va))
      next ne =>
        have hij : i < j := by omega
        rw [if_neg ne, dif_pos ⟨hij, rj.2⟩] at R
        rw [dif_pos ⟨hij, rj.2⟩]
        exact M.seq_later a b i p j _ hi he hij rj.2 R va
          (forced3 cl M j empty b 0 rj.2 (ok_empty input j) (nullOk_empty P c j) (rep0 j rj.2)
            (cl.seq a b he).2 (M.dem_seq_later a b i p j hi hij rj.2 dm va))
  | .alt a b, he =>
    have R := ev_inR P input i C (.alt a b) hi ok
    rw [ev.eq_def] at R ⊢
    dsimp only at R ⊢
    have m1 := mu_sub P c (C := C) (c.r_altl a b)
    have m2 := mu_sub P c (C := C) (c.r_altr a b)
    have va := forced3 cl M i C a p hi ok no rep (cl.alt a b he).1 (M.dem_alt a b i p hi dm)
    split
    next h =>
      rw [h] at va R
      exact M.alt_r a b i p _ hi he R va
        (forced3 cl M i C b p hi ok no rep (cl.alt a b he).2 (M.dem_alt_r a b i p hi dm va))
    next j h =>
      rw [h] at va R
      exact M.alt_l a b i p j hi he R va
  | .star a, he =>
    have R := ev_inR P input i C (.star a) hi ok
    rw [ev.eq_def] at R ⊢
    dsimp only at R ⊢
    have m1 := mu_sub P c (C := C) (c.r_star a)
    have va := forced3 cl M i C a p hi ok no rep (cl.star a he) (M.dem_star a i p hi dm)
    have ra := ev_inR P input i C a hi ok
    split
    next h => rw [h] at va; exact M.star_no a i p hi he va
    next j h =>
      rw [h] at va R
      dsimp only at R
      have rj := ra j h
      split
      next hj =>
        rw [dif_pos hj] at R
        exact M.star_more a i p j _ hi he hj.1 hj.2 R va
          (forced3 cl M j empty (.star a) 0 hj.2 (ok_empty input j) (nullOk_empty P c j)
            (rep0 j hj.2) he (M.dem_star_more a i p j hi hj.1 hj.2 dm va))
      next hj =>
        have q : j = i := by omega
        rw [q] at va; exact M.star_eps a i p hi he va
  | .not a, he =>
    rw [ev.eq_def]; dsimp only
    have m1 := mu_sub P c (C := C) (c.r_not a)
    have va := forced3 cl M i C a p hi ok no rep (cl.not a he) (M.dem_not a i p hi dm)
    have ra := ev_inR P input i C a hi ok
    split
    next h => rw [h] at va; exact M.not_ok a i p hi he va
    next j h => rw [h] at va; exact M.not_no a i p j hi he (h ▸ ra) va
termination_by (input.length - i, mu P c e C, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; apply Prod.Lex.right' <;> first | assumption | omega)

theorem slots_sound {S e} (cl : Closed P S) {s : SAsg k K} (M : Sat3 P input c K S e s)
    (he : S e) (r : Res) (hr : InR input 0 r) :
    s.Val e 0 0 r ↔ D P input (fun _ _ => none) (.ex e 0) r := by
  have F := forced3 P input c K cl M 0 empty e 0 (Nat.zero_le _) (ok_empty input 0)
    (nullOk_empty P c 0) (fun X => M.empty0 0 X (Nat.zero_le _)) he M.root
  have R := ev_inR P input 0 empty e (Nat.zero_le _) (ok_empty input 0)
  rw [paper_iff_ev]
  constructor
  · intro h; exact M.uniq e 0 0 _ _ (Nat.zero_le _) he hr R h F
  · rintro rfl; exact F

/-! ## Completeness: enough slots give a model -/

/-- `v` is a seed reached while growing `A` from context `C`. -/
def Seeds (i : Nat) (C : Ctx k) (A : Fin k) (v : Res) : Prop :=
  let f := fun v => ev P input i (set (proj P c A C) A v) (P A)
  ∃ h, v = nth f h ∧ ∀ m, m < h → rk (nth f m) < rk (nth f (m+1))

/-- The (position, context) pairs that evaluating `e0` actually visits. -/
inductive Dm (e0 : Expr k) : Expr k → Nat → Ctx k → Prop where
  | root : Dm e0 e0 0 empty
  | call {A i C v} : Dm e0 (.nt A) i C → C A = none → Seeds P input c i C A v →
      Dm e0 (P A) i (set (proj P c A C) A v)
  | seq {a b i C} : Dm e0 (.seq a b) i C → Dm e0 a i C
  | seq_same {a b i C} : Dm e0 (.seq a b) i C → ev P input i C a = some i → Dm e0 b i C
  | seq_later {a b i C j} : Dm e0 (.seq a b) i C → ev P input i C a = some j → i < j →
      j ≤ input.length → Dm e0 b j empty
  | alt {a b i C} : Dm e0 (.alt a b) i C → Dm e0 a i C
  | alt_r {a b i C} : Dm e0 (.alt a b) i C → ev P input i C a = none → Dm e0 b i C
  | star {a i C} : Dm e0 (.star a) i C → Dm e0 a i C
  | star_more {a i C j} : Dm e0 (.star a) i C → ev P input i C a = some j → i < j →
      j ≤ input.length → Dm e0 (.star a) j empty
  | not {a i C} : Dm e0 (.not a) i C → Dm e0 a i C

/-- The slots contain every context that evaluation calls for. -/
structure Covers (e0 : Expr k) (ctx : Nat → Fin (K+1) → Ctx k) : Prop where
  zero : ∀ i, ctx i 0 = empty
  good : ∀ i p, i ≤ input.length → Ok input i (ctx i p) ∧ NullOk P c i (ctx i p)
  closed : ∀ i p A v, i ≤ input.length → ctx i p A = none →
    Dm P input c e0 (.nt A) i (ctx i p) → Seeds P input c i (ctx i p) A v →
    ∃ t, ctx i t = set (proj P c A (ctx i p)) A v

theorem slots_complete (S e0) (ctx : Nat → Fin (K+1) → Ctx k)
    (cv : Covers P input c K e0 ctx) : ∃ s : SAsg k K, Sat3 P input c K S e0 s := by
  classical
  let tgt := fun i p A v =>
    if h : ∃ t, ctx i t = set (proj P c A (ctx i p)) A v then h.choose else (0 : Fin (K+1))
  let live := fun i p A v => ctx i p A = none ∧ Seeds P input c i (ctx i p) A v ∧
    Dm P input c e0 (.nt A) i (ctx i p)
  have spec : ∀ i p A v, i ≤ input.length → live i p A v →
      ctx i (tgt i p A v) = set (proj P c A (ctx i p)) A v := by
    intro i p A v hi h
    have ex := cv.closed i p A v hi h.1 h.2.2 h.2.1
    simp only [tgt, dif_pos ex]
    exact ex.choose_spec
  have hE : ∀ i p A, ctx i p A = none → proj P c A (ctx i p) A = none := by
    intro i p A h; simp [proj, h]
  refine ⟨
    { Val := fun e i p v => v = ev P input i (ctx i p) e
      Seed := fun i p X u => u = ctx i p X
      Cur := fun i p A v => live i p A v
      Lad := fun i p A v t => live i p A v ∧ (tgt i p A v).val ≤ t.val
      Kid := fun i p A v t => live i p A v ∧ t = tgt i p A v
      Dem := fun e i p => Dm P input c e0 e i (ctx i p) }, ?_⟩
  have M := model_sat P input S
  refine
    { root := ?_, dem_call := ?_, dem_seq := ?_, dem_seq_same := ?_, dem_seq_later := ?_,
      dem_alt := ?_, dem_alt_r := ?_, dem_star := ?_, dem_star_more := ?_, dem_not := ?_,
      empty0 := ?_, seed_uniq := ?_, start := ?_, need := ?_, lad_up := ?_, kid0 := ?_,
      kid := ?_, kid_self := ?_, kid_keep := ?_, kid_drop := ?_, grow := ?_, stop := ?_,
      hit := ?_, eps := ?_, chr_ok := ?_, chr_no := ?_, seq_no := ?_, seq_same := ?_,
      seq_later := ?_, alt_l := ?_, alt_r := ?_, star_no := ?_, star_eps := ?_,
      star_more := ?_, not_ok := ?_, not_no := ?_, uniq := ?_ }
  all_goals dsimp only
  · rw [cv.zero]; exact .root
  · intro A i p v t hi _ _ _ _ ⟨l, e⟩
    rw [e, spec i p A v hi l]; exact .call l.2.2 l.1 l.2.1
  · intro a b i p _ d; exact .seq d
  · intro a b i p _ d h; exact .seq_same d h.symm
  · intro a b i p j _ q r d h; rw [cv.zero]; exact .seq_later d h.symm q r
  · intro a b i p _ d; exact .alt d
  · intro a b i p _ d h; exact .alt_r d h.symm
  · intro a i p _ d; exact .star d
  · intro a i p j _ q r d h; rw [cv.zero]; exact .star_more d h.symm q r
  · intro a i p _ d; exact .not d
  · intro i X _; rw [cv.zero]; rfl
  · intro i p X u u' _ a b; rw [a, b]
  · intro A i p _ _ d h
    exact ⟨h.symm, ⟨0, rfl, fun m hm => absurd hm (Nat.not_lt_zero _)⟩, d⟩
  · intro A i p v _ _ _ _ h; exact ⟨h, by simp [Fin.last]; omega⟩
  · intro A i p v t t' _ e h; exact ⟨h.1, by omega⟩
  · intro A i p v _ h; exact ⟨h.1, Fin.ext (by have := h.2; simp at this ⊢; omega)⟩
  · intro A i p v t t' _ e h n
    refine ⟨h.1, Fin.ext ?_⟩
    have : ¬ (tgt i p A v).val ≤ t.val := fun q => n ⟨h.1, q⟩
    have := h.2; omega
  · intro A i p v t hi _ ⟨l, e⟩
    rw [e, spec i p A v hi l]; simp [set]
  · intro A X i p v t u hi r ne ⟨l, e⟩ hu
    rw [e, spec i p A v hi l, hu]; simp [set, ne, proj, r]
  · intro A X i p v t hi r ⟨l, e⟩
    rw [e, spec i p A v hi l]
    have ne : X ≠ A := by intro q; rw [q, c.r_self] at r; cases r
    simp [set, ne, proj, r]
  · intro A i p t v w hi _ _ _ _ cur ⟨l, e⟩ hw lt
    refine ⟨cur.1, ?_, cur.2.2⟩
    obtain ⟨h, ev', up⟩ := cur.2.1
    have e1 : w = nth (fun v => ev P input i (set (proj P c A (ctx i p)) A v) (P A)) (h+1) := by
      simp only [nth]; rw [← ev', hw, e, spec i p A v hi l]
    refine ⟨h+1, e1, fun m hm => ?_⟩
    by_cases q : m < h
    · exact up m q
    · have : m = h := by omega
      subst this; rw [← ev', ← e1]; exact lt
  · intro A i p t v w hi _ rv _ _ cur ⟨l, e⟩ hw nlt
    obtain ⟨ok, no⟩ := cv.good i p hi
    have okE : Ok input i (proj P c A (ctx i p)) := by
      intro X u h
      simp only [proj] at h
      split at h
      · exact ok X u h
      · cases h
    have f := body_inR P input i _ A hi okE
    obtain ⟨h, ev', up⟩ := cur.2.1
    obtain ⟨_, en⟩ := iter_nth input f h up
    have hw' : w = ev P input i (set (proj P c A (ctx i p)) A v) (P A) := by
      rw [hw, e, spec i p A v hi l]
    rw [proj_eq P input c i _ A hi ok no, ev]
    split
    next u hu => rw [hE i p A cur.1] at hu; cases hu
    next => rw [en, ← ev', iter_unfold input f v rv, ← hw', if_neg nlt]
  · intro A i p v _ _ _ h
    rw [ev]; split
    next w hw => rw [hw] at h; exact Option.some.inj h
    next hn => rw [hn] at h; cases h
  · intro i p _ _; simp [ev]
  · intro ch i p _ _ h; simp [ev, h]
  · intro ch i p _ _ h; simp [ev, h]
  · intro a b i p _ _ ha; rw [ev, ← ha]
  · intro a b i p w _ _ _ ha hb; rw [ev, ← ha]; simpa using hb
  · intro a b i p j w _ _ hij hj _ ha hb
    have : j ≠ i := by omega
    rw [cv.zero] at hb
    rw [ev, ← ha]; simp [this, hij, hj, hb]
  · intro a b i p j _ _ _ ha; rw [ev, ← ha]
  · intro a b i p w _ _ _ ha hb; rw [ev, ← ha]; exact hb
  · intro a i p _ _ ha; rw [ev, ← ha]
  · intro a i p _ _ ha; rw [ev, ← ha]; simp
  · intro a i p j w _ _ hij hj _ ha hb
    rw [cv.zero] at hb
    rw [ev, ← ha]; simp [hij, hj, hb]
  · intro a i p _ _ ha; rw [ev, ← ha]
  · intro a i p j _ _ _ ha; rw [ev, ← ha]
  · intro e i p v w _ _ _ _ a b; rw [a, b]

/-! ## Some finite K is always enough -/

def allFun {α} (vals : List α) : (m : Nat) → List (Fin m → α)
  | 0 => [fun x => x.elim0]
  | m+1 => vals.flatMap fun a => (allFun vals m).map fun f => Fin.cases a f

theorem mem_allFun {α} (vals : List α) :
    ∀ m (f : Fin m → α), (∀ x, f x ∈ vals) → f ∈ allFun vals m := by
  intro m
  induction m with
  | zero =>
    intro f _
    have : f = fun x => x.elim0 := funext fun x => x.elim0
    simp [allFun, this]
  | succ m ih =>
    intro f h
    simp only [allFun, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, h 0, fun x => f x.succ, ih _ (fun x => h _), ?_⟩
    funext x
    cases x using Fin.cases <;> rfl

theorem slots_enough (S e0) : ∃ K, ∃ s : SAsg k K, Sat3 P input c K S e0 s := by
  classical
  let vals : List (Option Res) :=
    none :: some none :: (List.range (input.length+1)).map (fun j => some (some j))
  let L : List (Ctx k) := empty :: allFun vals k
  let good := fun i (C : Ctx k) => Ok input i C ∧ NullOk P c i C
  let ctx : Nat → Fin ((allFun vals k).length + 1) → Ctx k := fun i p =>
    if good i (L[p.val]'(by have := p.isLt; simpa [L] using this)) then
      L[p.val]'(by have := p.isLt; simpa [L] using this) else empty
  refine ⟨_, slots_complete P input c _ S e0 ctx ?_⟩
  have g0 : ∀ i, good i (empty : Ctx k) := fun i => ⟨ok_empty input i, nullOk_empty P c i⟩
  have gd : ∀ i p, good i (ctx i p) := by
    intro i p; simp only [ctx]; split
    next h => exact h
    next => exact g0 i
  refine ⟨fun i => ?_, fun i p _ => gd i p, fun i p A v hi hn _ sd => ?_⟩
  · simp [ctx, L, g0]
  · obtain ⟨ok, no⟩ := gd i p
    have okE : Ok input i (proj P c A (ctx i p)) := by
      intro X u h
      simp only [proj] at h
      split at h
      · exact ok X u h
      · cases h
    have noE : NullOk P c i (proj P c A (ctx i p)) := nullOk_proj P c no
    have Qv : InR input i v ∧ (v = some i → c.nul (.nt A) = true) := by
      obtain ⟨h, e, _⟩ := sd
      rw [e]
      clear e
      generalize h = n
      induction n with
      | zero => exact ⟨inR_none _ _, fun q => by cases q⟩
      | succ n ih =>
        have okv := ok_set input okE (A := A) ih.1
        have nov := nullOk_set P c noE (A := A) ih.2
        exact ⟨body_inR P input i _ A hi okE _ ih.1,
          fun q => c.n_nt A (nul_sound P input c i _ _ hi okv nov q)⟩
    let C' := set (proj P c A (ctx i p)) A v
    have gC : good i C' := ⟨ok_set input okE Qv.1, nullOk_set P c noE Qv.2⟩
    have inL : C' ∈ L := by
      refine List.mem_cons_of_mem _ (mem_allFun vals k C' fun X => ?_)
      cases e : C' X with
      | none => simp [vals]
      | some u =>
        cases u with
        | none => simp [vals]
        | some j =>
          have := (gC.1 X _ e j rfl).2
          simp [vals]; omega
    obtain ⟨n, hn', e⟩ := List.mem_iff_getElem.mp inL
    refine ⟨⟨n, by simpa [L] using hn'⟩, ?_⟩
    simp only [ctx]
    rw [if_pos (by rw [e]; exact gC), e]

#print axioms slots_sound
#print axioms slots_complete
#print axioms slots_enough
end BLR
