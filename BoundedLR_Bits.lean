/- Binary end positions, per-expression contexts, and left-recursion rewrites.
   Build after BoundedLR.lean, BoundedLR_SCC.lean, BoundedLR_Sharp.lean. -/
import BoundedLR_Sharp
namespace BLR

variable {k : Nat} (P : Fin k → Expr k) (input : List Char) (c : Cert P) (L : Nat)

/-! ## A cell `(e,i,C)` only needs the seeds that `e` can run into -/

open Classical in
noncomputable def cutE (C : Ctx k) (e : Expr k) : Ctx k :=
  fun X => if Reach P c C e X then C X else none

theorem cutE_some {C e X v} (h : cutE P c C e X = some v) : Reach P c C e X ∧ C X = some v := by
  simp only [cutE] at h; split at h
  next r => exact ⟨r, h⟩
  next => cases h

theorem good_cutE {i C} (g : Good P input c i C) (e : Expr k) : Good P input c i (cutE P c C e) :=
  ⟨g.1, fun X v h => g.2.1 X v (cutE_some P c h).2, fun X h => g.2.2 X (cutE_some P c h).2⟩

theorem ev_cutE {i C} (g : Good P input c i C) (e : Expr k) :
    ev P input i C e = ev P input i (cutE P c C e) e :=
  dep4 P input c i C _ e g.1 g.2.1 g.2.2 fun X r => by simp [cutE, r]

theorem mu4_cutE (C : Ctx k) (e : Expr k) : mu4 P c e (cutE P c C e) ≤ mu4 P c e C := by
  classical
  have into : ∀ X, Reach P c (cutE P c C e) e X → Reach P c C e X := by
    intro X h
    induction h with
    | here h => exact .here h
    | step _ n d ih => exact .step ih (by simpa [cutE, ih] using n) d
  apply List.countP_mono_left
  intro X _ h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have r := into X h.1
  exact ⟨r, by simpa [cutE, r] using h.2⟩

/-! ## The encoding -/

structure Bits (k : Nat) where
  m   : Expr k → Nat → Ctx k → Prop                 -- cell matches
  f   : Expr k → Nat → Ctx k → Prop                 -- cell fails
  bit : Expr k → Nat → Ctx k → Nat → Prop           -- bit l of the end position
  dec : Expr k → Nat → Ctx k → Nat → Nat → Prop     -- the low t bits of the end spell q
  cur : Fin k → Nat → Ctx k → Res → Prop
  fin : Fin k → Nat → Ctx k → Res → Prop

/-- Unit clauses: cell = the constant `v`. -/
def Has (s : Bits k) (e : Expr k) (i : Nat) (C : Ctx k) : Res → Prop
  | none => s.f e i C
  | some j => s.m e i C ∧ ∀ l, l < L → (s.bit e i C l ↔ j.testBit l = true)

/-- Cell `x` copies cell `y`: each conjunct is one clause (per bit). -/
structure Copy (s : Bits k) (y : Expr k) (iy : Nat) (Cy : Ctx k)
    (x : Expr k) (ix : Nat) (Cx : Ctx k) : Prop where
  fail : s.f y iy Cy → s.f x ix Cx
  mat  : s.m y iy Cy → s.m x ix Cx
  one  : ∀ l, l < L → s.m y iy Cy → s.bit y iy Cy l → s.bit x ix Cx l
  zero : ∀ l, l < L → s.m y iy Cy → ¬ s.bit y iy Cy l → ¬ s.bit x ix Cx l

theorem copy_has {s : Bits k} {y iy Cy x ix Cx v} (h : Copy L s y iy Cy x ix Cx) (a : Has L s y iy Cy v) :
    Has L s x ix Cx v := by
  cases v with
  | none => exact h.fail a
  | some j =>
    refine ⟨h.mat a.1, fun l hl => ?_⟩
    constructor
    · intro b
      cases t : j.testBit l
      · have : ¬ s.bit y iy Cy l := fun q => by rw [(a.2 l hl)] at q; rw [t] at q; cases q
        exact absurd b (h.zero l hl a.1 this)
      · rfl
    · intro t; exact h.one l hl a.1 ((a.2 l hl).mpr t)

/-- The left child is a call whose seed is already fixed: no pivot search. -/
def Static (a : Expr k) (C : Ctx k) : Prop := ∃ X v, a = .nt X ∧ C X = some v

noncomputable def body (D : Ctx k) (A : Fin k) (v : Res) : Ctx k := cutE P c (set D A v) (P A)

structure BSat (W : Expr k → Nat → Ctx k → Prop) (s : Bits k) : Prop where
  excl : ∀ e i C, Good P input c i C → W e i C → s.m e i C → s.f e i C → False
  dec0 : ∀ e i C, Good P input c i C → W e i C → s.dec e i C 0 0
  dec1 : ∀ e i C t q, Good P input c i C → W e i C → t < L → s.dec e i C t q →
    s.bit e i C t → s.dec e i C (t+1) (q + 2^t)
  dec2 : ∀ e i C t q, Good P input c i C → W e i C → t < L → s.dec e i C t q →
    ¬ s.bit e i C t → s.dec e i C (t+1) q
  eps : ∀ i C, Good P input c i C → W .eps i C → Has L s .eps i C (some i)
  chr_ok : ∀ ch i C, Good P input c i C → W (.chr ch) i C → input[i]? = some ch →
    Has L s (.chr ch) i C (some (i+1))
  chr_no : ∀ ch i C, Good P input c i C → W (.chr ch) i C → input[i]? ≠ some ch →
    Has L s (.chr ch) i C none
  -- calls
  hit : ∀ A i C v, Good P input c i C → W (.nt A) i C → C A = some v → Has L s (.nt A) i C v
  start : ∀ A i C, Good P input c i C → W (.nt A) i C → C A = none →
    s.cur A i (cut P c C A) none
  grow : ∀ A i C v j, Good P input c i C → W (.nt A) i C → C A = none →
    Seed P input c i A v → Seed P input c i A (some j) → s.cur A i (cut P c C A) v →
    s.m (P A) i (body P c (cut P c C A) A v) →
    s.dec (P A) i (body P c (cut P c C A) A v) L j → rk v < rk (some j) →
    s.cur A i (cut P c C A) (some j)
  stop_fail : ∀ A i C v, Good P input c i C → W (.nt A) i C → C A = none →
    Seed P input c i A v → s.cur A i (cut P c C A) v →
    s.f (P A) i (body P c (cut P c C A) A v) → s.fin A i (cut P c C A) v
  stop_short : ∀ A i C v j, Good P input c i C → W (.nt A) i C → C A = none →
    Seed P input c i A v → Seed P input c i A (some j) → s.cur A i (cut P c C A) v →
    s.m (P A) i (body P c (cut P c C A) A v) →
    s.dec (P A) i (body P c (cut P c C A) A v) L j → ¬ rk v < rk (some j) →
    s.fin A i (cut P c C A) v
  call : ∀ A i C v, Good P input c i C → W (.nt A) i C → C A = none → InR input i v →
    s.fin A i (cut P c C A) v → Has L s (.nt A) i C v
  -- sequence, general: the pivot is decoded from the left child's bits
  seq_fail : ∀ a b i C, Good P input c i C → W (.seq a b) i C → ¬ Static a C →
    s.f a i (cutE P c C a) → s.f (.seq a b) i C
  seq_same : ∀ a b i C, Good P input c i C → W (.seq a b) i C → ¬ Static a C →
    s.m a i (cutE P c C a) → s.dec a i (cutE P c C a) L i →
    Copy L s b i (cutE P c C b) (.seq a b) i C
  seq_later : ∀ a b i C j, Good P input c i C → W (.seq a b) i C → ¬ Static a C →
    i < j → j ≤ input.length → s.m a i (cutE P c C a) → s.dec a i (cutE P c C a) L j →
    Copy L s b j empty (.seq a b) i C
  -- sequence, static pivot
  st_fail : ∀ X b i C, Good P input c i C → W (.seq (.nt X) b) i C → C X = some none →
    s.f (.seq (.nt X) b) i C
  st_same : ∀ X b i C, Good P input c i C → W (.seq (.nt X) b) i C → C X = some (some i) →
    Copy L s b i (cutE P c C b) (.seq (.nt X) b) i C
  st_later : ∀ X b i C j, Good P input c i C → W (.seq (.nt X) b) i C → C X = some (some j) →
    i < j → j ≤ input.length → Copy L s b j empty (.seq (.nt X) b) i C
  alt_l : ∀ a b i C, Good P input c i C → W (.alt a b) i C → s.m a i (cutE P c C a) →
    Copy L s a i (cutE P c C a) (.alt a b) i C
  alt_r : ∀ a b i C, Good P input c i C → W (.alt a b) i C → s.f a i (cutE P c C a) →
    Copy L s b i (cutE P c C b) (.alt a b) i C
  not_m : ∀ a i C, Good P input c i C → W (.not a) i C → s.m a i (cutE P c C a) →
    s.f (.not a) i C
  not_f : ∀ a i C, Good P input c i C → W (.not a) i C → s.f a i (cutE P c C a) →
    Has L s (.not a) i C (some i)
  star_f : ∀ a i C, Good P input c i C → W (.star a) i C → s.f a i (cutE P c C a) →
    Has L s (.star a) i C (some i)
  star_e : ∀ a i C, Good P input c i C → W (.star a) i C → s.m a i (cutE P c C a) →
    s.dec a i (cutE P c C a) L i → Has L s (.star a) i C (some i)
  star_m : ∀ a i C j, Good P input c i C → W (.star a) i C → i < j → j ≤ input.length →
    s.m a i (cutE P c C a) → s.dec a i (cutE P c C a) L j →
    Copy L s (.star a) j empty (.star a) i C

/-- Which cells are grounded (any superset works). -/
structure Cells (W : Expr k → Nat → Ctx k → Prop) : Prop where
  seq_a : ∀ a b i C, Good P input c i C → W (.seq a b) i C → W a i (cutE P c C a)
  seq_b : ∀ a b i C, Good P input c i C → W (.seq a b) i C → W b i (cutE P c C b)
  seq_j : ∀ a b i C j, Good P input c i C → W (.seq a b) i C → i < j → j ≤ input.length →
    W b j empty
  alt_a : ∀ a b i C, Good P input c i C → W (.alt a b) i C → W a i (cutE P c C a)
  alt_b : ∀ a b i C, Good P input c i C → W (.alt a b) i C → W b i (cutE P c C b)
  not : ∀ a i C, Good P input c i C → W (.not a) i C → W a i (cutE P c C a)
  star : ∀ a i C, Good P input c i C → W (.star a) i C → W a i (cutE P c C a)
  star_j : ∀ a i C j, Good P input c i C → W (.star a) i C → i < j → j ≤ input.length →
    W (.star a) j empty
  call : ∀ A i C v, Good P input c i C → W (.nt A) i C → C A = none → Seed P input c i A v →
    W (P A) i (body P c (cut P c C A) A v)

theorem has_dec {W s} (S : BSat P input c L W s) {e i C j} (g : Good P input c i C)
    (w : W e i C) (h : Has L s e i C (some j)) :
    ∀ t, t ≤ L → s.dec e i C t (j % 2^t) := by
  intro t
  induction t with
  | zero => intro _; simpa [Nat.mod_one] using S.dec0 e i C g w
  | succ t ih =>
    intro ht
    have d := ih (by omega)
    have e2 : j % 2^(t+1) = j % 2^t + 2^t * (j / 2^t % 2) := Nat.mod_pow_succ
    have tb : j.testBit t = decide (j / 2^t % 2 = 1) := Nat.testBit_to_div_mod
    cases q : j.testBit t
    · have z : j / 2^t % 2 = 0 := by
        rw [q] at tb; have := of_decide_eq_false tb.symm; omega
      rw [e2, z, Nat.mul_zero, Nat.add_zero]
      refine S.dec2 e i C t _ g w (by omega) d (fun b => ?_)
      rw [h.2 t (by omega), q] at b; cases b
    · have o : j / 2^t % 2 = 1 := by rw [q] at tb; exact of_decide_eq_true tb.symm
      rw [e2, o, Nat.mul_one]
      exact S.dec1 e i C t _ g w (by omega) d ((h.2 t (by omega)).mpr q)

theorem has_pivot {W s} (S : BSat P input c L W s) (hL : input.length < 2^L) {e i C j}
    (g : Good P input c i C) (w : W e i C) (h : Has L s e i C (some j))
    (hj : j ≤ input.length) : s.dec e i C L j := by
  have := has_dec P input c L S g w h L (Nat.le_refl _)
  rwa [Nat.mod_eq_of_lt (by omega)] at this

/-! ## Soundness: every satisfying assignment holds the true result in every cell -/

theorem bits_forced {W s} (S : BSat P input c L W s) (cl : Cells P input c W)
    (hL : input.length < 2^L) (i : Nat) (C : Ctx k) (e : Expr k)
    (g : Good P input c i C) (we : W e i C) : Has L s e i C (ev P input i C e) := by
  have hi := g.1
  have ok := g.2.1
  have no := g.2.2
  have g0 : ∀ j, j ≤ input.length → Good P input c j (empty : Ctx k) :=
    fun j hj => ⟨hj, ok_empty input j, nullOk_empty P c j⟩
  match e, we with
  | .eps, we => rw [ev.eq_def]; exact S.eps i C g we
  | .chr ch, we =>
    rw [ev.eq_def]; dsimp only
    split
    next h => exact S.chr_ok ch i C g we h
    next h => exact S.chr_no ch i C g we h
  | .nt A, we =>
    cases hC : C A with
    | some v =>
      have : ev P input i C (.nt A) = v := by
        rw [ev]; split
        next w hw => rw [hC] at hw; exact (Option.some.inj hw).symm
        next hw => rw [hC] at hw; cases hw
      rw [this]; exact S.hit A i C v g we hC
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
        fun v sd => ⟨hi, ok_set input okD sd.1, nullOk_set P c noD sd.2⟩
      have gb : ∀ v, Seed P input c i A v → Good P input c i (body P c D A v) :=
        fun v sd => good_cutE P input c (gd v sd) (P A)
      have step : ∀ v, Seed P input c i A v → Seed P input c i A (ev P input i (set D A v) (P A)) :=
        fun v sd => ⟨body_inR P input i D A hi okD v sd.1, fun q =>
          c.n_nt A (nul_sound P input c i _ _ hi (gd v sd).2.1 (gd v sd).2.2 q)⟩
      have child : ∀ v, Seed P input c i A v →
          Has L s (P A) i (body P c D A v) (ev P input i (set D A v) (P A)) := by
        intro v sd
        have m1 := mu4_call P c hC v
        have m2 := mu4_cutE P c (set D A v) (P A)
        have m3 : mu4 P c (P A) (body P c D A v) < mu4 P c (.nt A) C := Nat.lt_of_le_of_lt m2 m1
        have h := bits_forced S cl hL i (body P c D A v) (P A) (gb v sd)
          (cl.call A i C v g we hC sd)
        rwa [show ev P input i (body P c D A v) (P A) = ev P input i (set D A v) (P A) from
          (ev_cutE P input c (gd v sd) (P A)).symm] at h
      have loop : ∀ n v, input.length + 2 ≤ n + rk v → Seed P input c i A v → s.cur A i D v →
          s.fin A i D (iter (fun v => ev P input i (set D A v) (P A)) v n) := by
        intro n
        induction n with
        | zero => intro v h sd _; exact (no_room h (rk_le input sd.1)).elim
        | succ n ih =>
          intro v h sd cur
          have nx := step v sd
          have b := child v sd
          have wb := cl.call A i C v g we hC sd
          rw [iter]
          cases r : ev P input i (set D A v) (P A) with
          | none =>
            rw [r] at b
            rw [if_neg (by simp [rk])]
            exact S.stop_fail A i C v g we hC sd cur b
          | some j =>
            rw [r] at b nx
            have d := has_pivot P input c L S hL (gb v sd) wb b (nx.1 j rfl).2
            split
            next lt => exact ih _ (by omega) nx (S.grow A i C v j g we hC sd nx cur b.1 d lt)
            next nlt => exact S.stop_short A i C v j g we hC sd nx cur b.1 d nlt
      have eq : ev P input i D (.nt A) =
          iter (fun v => ev P input i (set D A v) (P A)) none (input.length + 2) := by
        rw [ev]; split
        next w hw => rw [hD] at hw; cases hw
        next => rfl
      refine S.call A i C _ g we hC R ?_
      rw [same, eq]
      exact loop _ none (by omega) ⟨inR_none _ _, fun q => by cases q⟩ (S.start A i C g we hC)
  | .seq a b, we =>
    have ra := ev_inR P input i C a hi ok
    have m1 := mu4_sub P c (C := C) (e := .seq a b) (e' := a) (fun _ h => Or.inl h)
    have ma := mu4_cutE P c C a
    have mb := mu4_cutE P c C b
    have gen : ¬ Static a C → Has L s a i (cutE P c C a) (ev P input i C a) := by
      intro _
      have h := bits_forced S cl hL i (cutE P c C a) a (good_cutE P input c g a)
        (cl.seq_a a b i C g we)
      rwa [← ev_cutE P input c g a] at h
    have same : ev P input i C a = some i → Has L s b i (cutE P c C b) (ev P input i C b) := by
      intro q
      have na := nul_sound P input c i C a hi ok no q
      have m2 := mu4_sub P c (C := C) (e := .seq a b) (e' := b) (fun _ h => Or.inr ⟨na, h⟩)
      have h := bits_forced S cl hL i (cutE P c C b) b (good_cutE P input c g b)
        (cl.seq_b a b i C g we)
      rwa [← ev_cutE P input c g b] at h
    have later : ∀ j, i < j → j ≤ input.length → Has L s b j empty (ev P input j empty b) :=
      fun j q r => bits_forced S cl hL j empty b (g0 j r) (cl.seq_j a b i C j g we q r)
    rw [ev.eq_def]; dsimp only
    split
    next h =>
      by_cases st : Static a C
      · obtain ⟨X, v, rfl, hX⟩ := st
        have : ev P input i C (.nt X) = v := by
          rw [ev]; split
          next w hw => rw [hX] at hw; exact (Option.some.inj hw).symm
          next hw => rw [hX] at hw; cases hw
        rw [this] at h; subst h
        exact S.st_fail X b i C g we hX
      · have va := gen st; rw [h] at va
        exact S.seq_fail a b i C g we st va
    next j h =>
      have rj := ra j h
      have hv : ∀ X v, a = .nt X → C X = some v → v = some j := by
        intro X v ea hX
        subst ea
        have : ev P input i C (.nt X) = v := by
          rw [ev]; split
          next w hw => rw [hX] at hw; exact (Option.some.inj hw).symm
          next hw => rw [hX] at hw; cases hw
        rw [← this, h]
      split
      next q =>
        have h' : ev P input i C a = some i := by rw [h, q]
        by_cases st : Static a C
        · obtain ⟨X, v, ea, hX⟩ := st
          have := hv X v ea hX
          subst ea; rw [this, q] at hX
          exact copy_has L (S.st_same X b i C g we hX) (same h')
        · have va := gen st; rw [h'] at va
          have d := has_pivot P input c L S hL (good_cutE P input c g a) (cl.seq_a a b i C g we) va hi
          exact copy_has L (S.seq_same a b i C g we st va.1 d) (same h')
      next ne =>
        have hij : i < j := by omega
        rw [dif_pos ⟨hij, rj.2⟩]
        by_cases st : Static a C
        · obtain ⟨X, v, ea, hX⟩ := st
          have := hv X v ea hX
          subst ea; rw [this] at hX
          exact copy_has L (S.st_later X b i C j g we hX hij rj.2) (later j hij rj.2)
        · have va := gen st; rw [h] at va
          have d := has_pivot P input c L S hL (good_cutE P input c g a) (cl.seq_a a b i C g we)
            va rj.2
          exact copy_has L (S.seq_later a b i C j g we st hij rj.2 va.1 d) (later j hij rj.2)
  | .alt a b, we =>
    have m1 := mu4_sub P c (C := C) (e := .alt a b) (e' := a) (fun _ h => Or.inl h)
    have m2 := mu4_sub P c (C := C) (e := .alt a b) (e' := b) (fun _ h => Or.inr h)
    have ma := mu4_cutE P c C a
    have mb := mu4_cutE P c C b
    have va : Has L s a i (cutE P c C a) (ev P input i C a) := by
      have h := bits_forced S cl hL i (cutE P c C a) a (good_cutE P input c g a)
        (cl.alt_a a b i C g we)
      rwa [← ev_cutE P input c g a] at h
    have vb : Has L s b i (cutE P c C b) (ev P input i C b) := by
      have h := bits_forced S cl hL i (cutE P c C b) b (good_cutE P input c g b)
        (cl.alt_b a b i C g we)
      rwa [← ev_cutE P input c g b] at h
    rw [ev.eq_def]; dsimp only
    split
    next h => rw [h] at va; exact copy_has L (S.alt_r a b i C g we va) vb
    next j h => rw [h] at va; exact copy_has L (S.alt_l a b i C g we va.1) va
  | .star a, we =>
    have ra := ev_inR P input i C a hi ok
    have m1 := mu4_sub P c (C := C) (e := .star a) (e' := a) (fun _ h => h)
    have ma := mu4_cutE P c C a
    have va : Has L s a i (cutE P c C a) (ev P input i C a) := by
      have h := bits_forced S cl hL i (cutE P c C a) a (good_cutE P input c g a)
        (cl.star a i C g we)
      rwa [← ev_cutE P input c g a] at h
    have wa := cl.star a i C g we
    have ga := good_cutE P input c g a
    rw [ev.eq_def]; dsimp only
    split
    next h => rw [h] at va; exact S.star_f a i C g we va
    next j h =>
      rw [h] at va
      have rj := ra j h
      have d := has_pivot P input c L S hL ga wa va rj.2
      split
      next hj =>
        exact copy_has L (S.star_m a i C j g we hj.1 hj.2 va.1 d)
          (bits_forced S cl hL j empty (.star a) (g0 j hj.2) (cl.star_j a i C j g we hj.1 hj.2))
      next hj =>
        have q : j = i := by omega
        rw [q] at d; exact S.star_e a i C g we va.1 d
  | .not a, we =>
    have m1 := mu4_sub P c (C := C) (e := .not a) (e' := a) (fun _ h => h)
    have ma := mu4_cutE P c C a
    have va : Has L s a i (cutE P c C a) (ev P input i C a) := by
      have h := bits_forced S cl hL i (cutE P c C a) a (good_cutE P input c g a)
        (cl.not a i C g we)
      rwa [← ev_cutE P input c g a] at h
    rw [ev.eq_def]; dsimp only
    split
    next h => rw [h] at va; exact S.not_f a i C g we va
    next j h => rw [h] at va; exact S.not_m a i C g we va.1
termination_by (input.length - i, mu4 P c e C, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; apply Prod.Lex.right' <;> first | assumption | omega)

/-- What a solver's model says about a cell is exactly the semantic result. -/
theorem bits_exact {W s} (S : BSat P input c L W s) (cl : Cells P input c W)
    (hL : input.length < 2^L) {e i C} (g : Good P input c i C) (we : W e i C) :
    (s.m e i C ↔ ∃ j, ev P input i C e = some j) ∧
    (s.f e i C ↔ ev P input i C e = none) ∧
    (∀ j, ev P input i C e = some j → ∀ l, l < L → (s.bit e i C l ↔ j.testBit l = true)) := by
  have h := bits_forced P input c L S cl hL i C e g we
  cases r : ev P input i C e with
  | none =>
    rw [r] at h
    exact ⟨⟨fun a => (S.excl e i C g we a h).elim, fun ⟨_, q⟩ => by cases q⟩,
      ⟨fun _ => rfl, fun _ => h⟩, fun _ q => by cases q⟩
  | some j =>
    rw [r] at h
    refine ⟨⟨fun _ => ⟨j, rfl⟩, fun _ => h.1⟩,
      ⟨fun a => (S.excl e i C g we h.1 a).elim, fun q => by cases q⟩, fun j' q => ?_⟩
    cases q; exact h.2

/-! ## The clauses are satisfiable -/

def val (e : Expr k) (i : Nat) (C : Ctx k) : Nat := (ev P input i C e).getD 0

def bmodel : Bits k :=
  { m := fun e i C => ev P input i C e ≠ none
    f := fun e i C => ev P input i C e = none
    bit := fun e i C l => (val P input e i C).testBit l = true
    dec := fun e i C t q => q = val P input e i C % 2^t
    cur := fun A i D v => let g := fun v => ev P input i (set D A v) (P A)
      ∃ h, v = nth g h ∧ ∀ n, n < h → rk (nth g n) < rk (nth g (n+1))
    fin := fun A i D v => D A = none → v = ev P input i D (.nt A) }

theorem bm_has {e i C v} (h : ev P input i C e = v) : Has L (bmodel P input) e i C v := by
  cases v with
  | none => exact h
  | some j => exact ⟨by simp [bmodel, h], fun l _ => by simp [bmodel, val, h]⟩

theorem bm_copy {y iy Cy x ix Cx} (h : ev P input ix Cx x = ev P input iy Cy y) :
    Copy L (bmodel P input) y iy Cy x ix Cx :=
  { fail := fun a => h.trans a
    mat := fun a b => a (h.symm.trans b)
    one := fun _ _ _ b => by simpa [bmodel, val, h] using b
    zero := fun _ _ _ b => by simpa [bmodel, val, h] using b }

theorem bmodel_sat (W) (hL : input.length < 2^L) : BSat P input c L W (bmodel P input) := by
  have M := model_sat P input (fun _ : Expr k => True)
  have small : ∀ e i C, Good P input c i C → val P input e i C < 2^L := by
    intro e i C g
    have r := ev_inR P input i C e g.1 g.2.1
    unfold val
    cases h : ev P input i C e with
    | none => simp; exact Nat.two_pow_pos L
    | some j => have := (r j h).2; simp; omega
  have piv : ∀ e i C j, Good P input c i C → (bmodel P input).m e i C →
      (bmodel P input).dec e i C L j → ev P input i C e = some j := by
    intro e i C j g hm hd
    have hd' : j = val P input e i C := by
      have := small e i C g
      simp only [bmodel] at hd; rwa [Nat.mod_eq_of_lt this] at hd
    cases h : ev P input i C e with
    | none => exact absurd h hm
    | some x => simp [val, h] at hd'; rw [hd']
  have cutq : ∀ i C (g : Good P input c i C) a, ev P input i (cutE P c C a) a = ev P input i C a :=
    fun i C g a => (ev_cutE P input c g a).symm
  have hitv : ∀ i (C : Ctx k) X v, C X = some v → ev P input i C (.nt X) = v := by
    intro i C X v h
    rw [ev]; split
    next w hw => rw [h] at hw; exact (Option.some.inj hw).symm
    next hw => rw [h] at hw; cases hw
  have callq : ∀ i C (A : Fin k), Good P input c i C →
      ev P input i C (.nt A) = ev P input i (cut P c C A) (.nt A) := fun i C A g =>
    dep4 P input c i C _ _ g.1 g.2.1 g.2.2 fun X r => (cut_in P c r).symm
  have gD : ∀ i C (A : Fin k) v, Good P input c i C → Seed P input c i A v →
      Good P input c i (set (cut P c C A) A v) := fun i C A v g sd =>
    ⟨g.1, ok_set input (fun X u h => g.2.1 X u (cut_some P c h).2) sd.1,
      nullOk_set P c (fun X h => g.2.2 X (cut_some P c h).2) sd.2⟩
  have bq : ∀ i C (A : Fin k) v, Good P input c i C → Seed P input c i A v →
      ev P input i (body P c (cut P c C A) A v) (P A)
        = ev P input i (set (cut P c C A) A v) (P A) := fun i C A v g sd =>
    cutq i _ (gD i C A v g sd) (P A)
  have gB : ∀ i C (A : Fin k) v, Good P input c i C → Seed P input c i A v →
      Good P input c i (body P c (cut P c C A) A v) := fun i C A v g sd =>
    good_cutE P input c (gD i C A v g sd) (P A)
  have finish : ∀ i C (A : Fin k) v, Good P input c i C → C A = none → Seed P input c i A v →
      (bmodel P input).cur A i (cut P c C A) v →
      ¬ rk v < rk (ev P input i (set (cut P c C A) A v) (P A)) →
      (bmodel P input).fin A i (cut P c C A) v := by
    intro i C A v g _ sv ⟨h, e, up⟩ nlt hD
    have okD : Ok input i (cut P c C A) := fun X u q => g.2.1 X u (cut_some P c q).2
    have f := body_inR P input i _ A g.1 okD
    obtain ⟨_, en⟩ := iter_nth input f h up
    rw [ev]; split
    next u hu => rw [hD] at hu; cases hu
    next => rw [en, ← e, iter_unfold input f v sv.1, if_neg nlt]
  exact
    { excl := fun e i C _ _ a b => a b
      dec0 := fun e i C _ _ => by simp [bmodel, Nat.mod_one]
      dec1 := fun e i C t q _ _ _ d b => by
        simp only [bmodel] at d b ⊢
        rw [Nat.testBit_to_div_mod] at b
        rw [Nat.mod_pow_succ, of_decide_eq_true b, d, Nat.mul_one]
      dec2 := fun e i C t q _ _ _ d b => by
        simp only [bmodel] at d b ⊢
        rw [Nat.testBit_to_div_mod, decide_eq_true_eq] at b
        have z : val P input e i C / 2^t % 2 = 0 := by omega
        rw [Nat.mod_pow_succ, z, d, Nat.mul_zero, Nat.add_zero]
      eps := fun i C _ _ => bm_has P input L (by simp [ev])
      chr_ok := fun a i C _ _ h => bm_has P input L (by simp [ev, h])
      chr_no := fun a i C _ _ h => bm_has P input L (by simp [ev, h])
      hit := fun A i C v _ _ h => bm_has P input L (hitv i C A v h)
      start := fun A i C _ _ _ => ⟨0, rfl, fun n h => absurd h (Nat.not_lt_zero _)⟩
      grow := fun A i C v j g _ _ sv _ cur hm hd lt => by
        obtain ⟨h, e, up⟩ := cur
        have r := piv _ _ _ _ (gB i C A v g sv) hm hd
        rw [bq i C A v g sv] at r
        have e1 : some j = nth (fun v => ev P input i (set (cut P c C A) A v) (P A)) (h+1) := by
          simp only [nth]; rw [← e, r]
        refine ⟨h+1, e1, fun n hn => ?_⟩
        by_cases q : n < h
        · exact up n q
        · have : n = h := by omega
          subst this; rw [← e, ← e1]; exact lt
      stop_fail := fun A i C v g _ hC sv cur hf => by
        refine finish i C A v g hC sv cur ?_
        have : ev P input i (set (cut P c C A) A v) (P A) = none := (bq i C A v g sv).symm.trans hf
        rw [this]; simp [rk]
      stop_short := fun A i C v j g _ hC sv _ cur hm hd nlt => by
        have r := piv _ _ _ _ (gB i C A v g sv) hm hd
        rw [bq i C A v g sv] at r
        exact finish i C A v g hC sv cur (by rw [r]; exact nlt)
      call := fun A i C v g _ hC _ h => bm_has P input L (by
        have hD : cut P c C A A = none := by rw [cut_in P c (.here rfl)]; exact hC
        exact (callq i C A g).trans (h hD).symm)
      seq_fail := fun a b i C g _ _ h => by
        have h' : ev P input i C a = none := (cutq i C g a).symm.trans h
        show ev P input i C (.seq a b) = none
        rw [ev, h']
      seq_same := fun a b i C g _ _ hm hd => bm_copy P input L (by
        have h := piv _ _ _ _ (good_cutE P input c g a) hm hd
        rw [cutq i C g a] at h
        rw [cutq i C g b, ev, h]; simp)
      seq_later := fun a b i C j g _ _ q r hm hd => bm_copy P input L (by
        have h := piv _ _ _ _ (good_cutE P input c g a) hm hd
        rw [cutq i C g a] at h
        have : j ≠ i := by omega
        rw [ev, h]; simp [this, q, r])
      st_fail := fun X b i C _ _ h => by
        show ev P input i C (.seq (.nt X) b) = none
        rw [ev, hitv i C X none h]
      st_same := fun X b i C g _ h => bm_copy P input L (by
        rw [cutq i C g b, ev, hitv i C X _ h]; simp)
      st_later := fun X b i C j _ _ h q r => bm_copy P input L (by
        have : j ≠ i := by omega
        rw [ev, hitv i C X _ h]; simp [this, q, r])
      alt_l := fun a b i C g _ h => bm_copy P input L (by
        rw [cutq i C g a, ev]
        cases q : ev P input i C a with
        | none => exact absurd ((cutq i C g a).trans q) h
        | some j => rfl)
      alt_r := fun a b i C g _ h => bm_copy P input L (by
        have h' : ev P input i C a = none := (cutq i C g a).symm.trans h
        rw [cutq i C g b, ev, h'])
      not_m := fun a i C g _ h => by
        show ev P input i C (.not a) = none
        cases q : ev P input i C a with
        | none => exact absurd ((cutq i C g a).trans q) h
        | some j => rw [ev, q]
      not_f := fun a i C g _ h => bm_has P input L (by
        have h' : ev P input i C a = none := (cutq i C g a).symm.trans h
        rw [ev, h'])
      star_f := fun a i C g _ h => bm_has P input L (by
        have h' : ev P input i C a = none := (cutq i C g a).symm.trans h
        rw [ev, h'])
      star_e := fun a i C g _ hm hd => bm_has P input L (by
        have h := piv _ _ _ _ (good_cutE P input c g a) hm hd
        rw [cutq i C g a] at h
        rw [ev, h]; simp)
      star_m := fun a i C j g _ q r hm hd => bm_copy P input L (by
        have h := piv _ _ _ _ (good_cutE P input c g a) hm hd
        rw [cutq i C g a] at h
        rw [ev, h]; simp [q, r]) }

/-! ## Rewrites that remove work before grounding -/

/-- `A x / A y  =  A (x / y)` (holds for any left factor). -/
theorem factor (i : Nat) (C : Ctx k) (a x y : Expr k) :
    ev P input i C (.alt (.seq a x) (.seq a y)) = ev P input i C (.seq a (.alt x y)) := by
  rw [ev.eq_def P input i C (.alt (.seq a x) (.seq a y))]
  dsimp only
  rw [ev.eq_def P input i C (.seq a x), ev.eq_def P input i C (.seq a y),
    ev.eq_def P input i C (.seq a (.alt x y))]
  dsimp only
  cases ev P input i C a with
  | none => rfl
  | some j =>
    dsimp only
    by_cases q : j = i
    · simp only [if_pos q]; rw [ev.eq_def P input i C (.alt x y)]
    · simp only [if_neg q]
      by_cases r : i < j ∧ j ≤ input.length
      · simp only [dif_pos r]; rw [ev.eq_def P input j empty (.alt x y)]
      · simp only [dif_neg r]

/-- `A <- A α / β`, where neither α nor β can see `A`'s seed, is just `β α*`. -/
theorem direct_lr (i : Nat) (C : Ctx k) (A : Fin k) (α β : Expr k) (hi : i ≤ input.length)
    (ok : Ok input i C) (hC : C A = none) (hP : P A = .alt (.seq (.nt A) α) β)
    (hα : ∀ v, ev P input i (set C A v) α = ev P input i C α)
    (hβ : ∀ v, ev P input i (set C A v) β = ev P input i C β) :
    ev P input i C (.nt A) = ev P input i C (.seq β (.star α)) := by
  have f := body_inR P input i C A hi ok
  have hitv : ∀ v, ev P input i (set C A v) (.nt A) = v := by
    intro v; rw [ev]; split
    next w hw => simp [set] at hw; exact hw.symm
    next hw => simp [set] at hw
  have bb := ev_inR P input i C β hi ok
  -- the context in which α* runs after reaching position j
  let K : Nat → Ctx k := fun j => if j = i then C else empty
  have okK : ∀ j, Ok input j (K j) := by
    intro j; simp only [K]; split
    next q => rw [q]; exact ok
    next => exact ok_empty input j
  have later : ∀ j, ev P input i (set C A (some j)) (.alt (.seq (.nt A) α) β) =
      match ev P input j (K j) α with
      | some w => if j = i ∨ (i < j ∧ j ≤ input.length) then some w else ev P input i C β
      | none => ev P input i C β := by
    intro j
    rw [ev.eq_def P input i _ (.alt (.seq (.nt A) α) β)]
    dsimp only
    rw [ev.eq_def P input i _ (.seq (.nt A) α)]
    dsimp only
    rw [hitv, hβ]
    dsimp only
    by_cases q : j = i
    · have : ev P input j (K j) α = ev P input i C α := by simp only [K, if_pos q]; rw [q]
      rw [this, if_pos q, hα]
      cases ev P input i C α <;> simp [q]
    · have : K j = empty := by simp [K, q]
      rw [this, if_neg q]
      by_cases r : i < j ∧ j ≤ input.length
      · rw [dif_pos r]; cases ev P input j empty α <;> simp [r]
      · rw [dif_neg r]; cases ev P input j empty α <;> simp [q, r]
  have starq : ∀ j, ev P input j (K j) (.star α) =
      match ev P input j (K j) α with
      | none => some j
      | some w => if _h : j < w ∧ w ≤ input.length then ev P input w empty (.star α) else some j := by
    intro j; rw [ev]; cases ev P input j (K j) α <;> rfl
  have loop : ∀ n j j0, input.length - j = n → ev P input i C β = some j0 → j0 ≤ j →
      j ≤ input.length →
      iter (fun v => ev P input i (set C A v) (P A)) (some j) (input.length+2)
        = ev P input j (K j) (.star α) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro j j0 hn hb h0 hj
      have ij : i ≤ j := Nat.le_trans (bb j0 hb).1 h0
      have rj : InR input i (some j) := fun x e => by cases e; exact ⟨ij, hj⟩
      have inpos : j = i ∨ (i < j ∧ j ≤ input.length) := by omega
      rw [iter_unfold input f (some j) rj, hP, later j, starq j]
      cases q : ev P input j (K j) α with
      | none =>
        simp only [hb]
        rw [if_neg (by simp [rk]; omega)]
      | some w =>
        simp only [if_pos inpos]
        have rw' := ev_inR P input j (K j) α hj (okK j) w q
        by_cases lt : j < w
        · rw [if_pos (by simp [rk]; omega), dif_pos ⟨lt, rw'.2⟩, ← hP]
          have : K w = empty := by
            have : w ≠ i := by omega
            simp [K, this]
          rw [← this]
          exact ih (input.length - w) (by omega) w j0 rfl hb (by omega) rw'.2
        · rw [if_neg (by simp [rk]; omega), dif_neg (by omega)]
  have lhs : ev P input i C (.nt A) =
      iter (fun v => ev P input i (set C A v) (P A)) none (input.length + 2) := by
    rw [ev]; split
    next w hw => rw [hC] at hw; cases hw
    next => rfl
  have first : ev P input i (set C A none) (P A) = ev P input i C β := by
    rw [hP, ev.eq_def P input i _ (.alt (.seq (.nt A) α) β)]
    dsimp only
    rw [ev.eq_def P input i _ (.seq (.nt A) α)]
    dsimp only
    rw [hitv, hβ]
  rw [lhs, iter_unfold input f none (inR_none _ _), first,
    ev.eq_def P input i C (.seq β (.star α))]
  dsimp only
  cases hb : ev P input i C β with
  | none => simp [rk]
  | some j =>
    have r : i ≤ j ∧ j ≤ input.length := by
      exact bb j hb
    rw [if_pos (by simp [rk])]
    rw [loop _ j j rfl hb (Nat.le_refl _) r.2]
    dsimp only
    by_cases q : j = i
    · simp only [if_pos q, K]; rw [q]
    · have : i < j ∧ j ≤ input.length := by omega
      simp only [if_neg q, dif_pos this, K]

theorem alt_assoc (i : Nat) (C : Ctx k) (x y z : Expr k) :
    ev P input i C (.alt x (.alt y z)) = ev P input i C (.alt (.alt x y) z) := by
  rw [ev.eq_def P input i C (.alt x (.alt y z)), ev.eq_def P input i C (.alt (.alt x y) z)]
  dsimp only
  rw [ev.eq_def P input i C (.alt y z), ev.eq_def P input i C (.alt x y)]
  dsimp only
  cases ev P input i C x <;> rfl

/-- `direct_lr` with a static side condition: neither α nor β can run into `A`. -/
theorem direct_lr_static (i : Nat) (C : Ctx k) (A : Fin k) (α β : Expr k)
    (g : Good P input c i C) (hC : C A = none) (hP : P A = .alt (.seq (.nt A) α) β)
    (hα : ¬ Reach P c C α A) (hβ : ¬ Reach P c C β A) :
    ev P input i C (.nt A) = ev P input i C (.seq β (.star α)) := by
  have indep : ∀ (e : Expr k), ¬ Reach P c C e A → ∀ v,
      ev P input i (set C A v) e = ev P input i C e := by
    intro e h v
    refine (dep4 P input c i C _ e g.1 g.2.1 g.2.2 fun X r => ?_).symm
    have : X ≠ A := fun q => h (q ▸ r)
    simp [set, this]
  exact direct_lr P input i C A α β g.1 g.2.1 hC hP (indep α hα) (indep β hβ)

#print axioms direct_lr_static
#print axioms alt_assoc
#print axioms bits_exact
#print axioms bmodel_sat
#print axioms factor
#print axioms direct_lr
end BLR
