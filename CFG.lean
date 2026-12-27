/- Bounded CFG problems after Axelsson, Heljanko, Lange (ICALP 2008), as a clause
   theory with no existentials.  Lean 4.15, no Mathlib.  Check: lean CFG.lean -/
namespace CFG

/-- Right-hand sides of binary normal form. -/
inductive Rhs (k : Nat) where
  | eps | term (c : Char) | unit (B : Fin k) | bin (B C : Fin k)

variable {k : Nat} (G : Fin k → List (Rhs k)) (w : List Char)

/-- `Gen G A u`: there is a parse tree with root `A` and leaves `u`. -/
inductive Gen : Fin k → List Char → Prop where
  | eps {A} : .eps ∈ G A → Gen A []
  | term {A c} : .term c ∈ G A → Gen A [c]
  | unit {A B u} : .unit B ∈ G A → Gen B u → Gen A u
  | bin {A B C u v} : .bin B C ∈ G A → Gen B u → Gen C v → Gen A (u ++ v)

/-- `A` derives `B` over the same span. -/
def Step (A B : Fin k) : Prop :=
  .unit B ∈ G A ∨ (∃ C, .bin B C ∈ G A ∧ Gen G C []) ∨ (∃ C, .bin C B ∈ G A ∧ Gen G C [])

/-- The paper's acyclicity requirement (self-loops are simply ignored). -/
def Acyclic (rank : Fin k → Nat) : Prop := ∀ A B, Step G A B → B ≠ A → rank B < rank A

/-- The ways a nonempty span `i..j` of `A` can be justified. -/
inductive Alt (k : Nat) where
  | term (c : Char) | step (B : Fin k) | bin (B C : Fin k) (m : Nat)

def Legal (A : Fin k) (i j : Nat) : Alt k → Prop
  | .term c => .term c ∈ G A ∧ j = i + 1
  | .step B => Step G A B ∧ B ≠ A
  | .bin B C m => .bin B C ∈ G A ∧ i < m ∧ m < j

/-- `alts A i j` lists exactly the legal alternatives, in any order. -/
def Lists (alts : Fin k → Nat → Nat → List (Alt k)) : Prop :=
  ∀ A i j a, a ∈ alts A i j ↔ Legal G A i j a

structure Asg (k : Nat) where
  D : Fin k → Nat → Nat → Prop          -- A derives positions i..j
  P : Fin k → Nat → Nat → Nat → Prop    -- ladder: a justification is among the first m

/-- Forward clauses (the paper's R←): derivable implies `D`. -/
structure Fwd (s : Asg k) : Prop where
  term : ∀ A c i, .term c ∈ G A → w[i]? = some c → s.D A i (i+1)
  step : ∀ A B i j, Step G A B → B ≠ A → i < j → j ≤ w.length → s.D B i j → s.D A i j
  bin : ∀ A B C i m j, .bin B C ∈ G A → i < m → m < j → j ≤ w.length →
    s.D B i m → s.D C m j → s.D A i j

/-- Support clauses (the paper's R→): `D` implies derivable. -/
structure Sup (alts : Fin k → Nat → Nat → List (Alt k)) (s : Asg k) : Prop where
  p0 : ∀ A i j, i < j → j ≤ w.length → ¬ s.P A i j 0
  top : ∀ A i j, i < j → j ≤ w.length → s.D A i j → s.P A i j (alts A i j).length
  term : ∀ A i j m c, i < j → j ≤ w.length → (alts A i j)[m]? = some (.term c) →
    s.P A i j (m+1) → ¬ s.P A i j m → w[i]? = some c
  step : ∀ A i j m B, i < j → j ≤ w.length → (alts A i j)[m]? = some (.step B) →
    s.P A i j (m+1) → ¬ s.P A i j m → s.D B i j
  binl : ∀ A i j m B C x, i < j → j ≤ w.length → (alts A i j)[m]? = some (.bin B C x) →
    s.P A i j (m+1) → ¬ s.P A i j m → s.D B i x
  binr : ∀ A i j m B C x, i < j → j ≤ w.length → (alts A i j)[m]? = some (.bin B C x) →
    s.P A i j (m+1) → ¬ s.P A i j m → s.D C x j

def slice (i j : Nat) : List Char := (w.drop i).take (j - i)

theorem slice_length {i j} (h : i ≤ j) (hj : j ≤ w.length) : (slice w i j).length = j - i := by
  simp [slice]; omega

theorem slice_append {i m j} (h1 : i ≤ m) (h2 : m ≤ j) :
    slice w i m ++ slice w m j = slice w i j := by
  have e : j - i = (m - i) + (j - m) := by omega
  have d : (w.drop i).drop (m - i) = w.drop m := by
    rw [List.drop_drop]; congr 1; omega
  simp only [slice, e, List.take_add, d]

theorem slice_one {i c} (h : w[i]? = some c) : slice w i (i+1) = [c] := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have e : i + 1 - i = 1 := by omega
  rw [slice, e, List.drop_eq_getElem_cons hi]; rfl

theorem split_slice {i j u v} (hij : i ≤ j) (hj : j ≤ w.length) (e : u ++ v = slice w i j) :
    u = slice w i (i + u.length) ∧ v = slice w (i + u.length) j ∧ i + u.length ≤ j := by
  have len := congrArg List.length e
  rw [List.length_append, slice_length w hij hj] at len
  have h2 : i + u.length ≤ j := by omega
  rw [← slice_append w (i := i) (m := i + u.length) (j := j) (by omega) h2] at e
  have := List.append_inj e (by rw [slice_length w (by omega) (by omega)]; omega)
  exact ⟨this.1, this.2, h2⟩

/-- Lemma 5 of the paper: forward clauses catch every derivation. -/
theorem fwd_complete {s} (F : Fwd G w s) {A u} (d : Gen G A u) :
    ∀ i j, i < j → j ≤ w.length → u = slice w i j → s.D A i j := by
  induction d with
  | eps _ =>
    intro i j h hj e
    have := congrArg List.length e
    rw [slice_length w (by omega) hj] at this; simp at this; omega
  | @term A c r =>
    intro i j h hj e
    have len := congrArg List.length e
    rw [slice_length w (by omega) hj] at len; simp at len
    have : j = i + 1 := by omega
    subst this
    refine F.term A c i r (And.right (a := 0 < i + 1 - i) ?_)
    have q : (slice w i (i+1))[0]? = some c := by rw [← e]; rfl
    simpa [slice, List.getElem?_take, List.getElem?_drop] using q
  | @unit A B u r _ ih =>
    intro i j h hj e
    by_cases q : B = A
    · exact q ▸ ih i j h hj e
    · exact F.step A B i j (.inl r) q h hj (ih i j h hj e)
  | @bin A B C u v r db dc ihb ihc =>
    intro i j h hj e
    obtain ⟨eu, ev, hm⟩ := split_slice w (by omega) hj e
    have len := congrArg List.length e
    rw [List.length_append, slice_length w (by omega) hj] at len
    by_cases hu : u = []
    · subst hu
      have ev' : v = slice w i j := by simpa using e
      have dC := ihc i j h hj ev'
      by_cases q : C = A
      · exact q ▸ dC
      · exact F.step A C i j (.inr (.inr ⟨B, r, db⟩)) q h hj dC
    by_cases hv : v = []
    · subst hv
      have eu' : u = slice w i j := by simpa using e
      have dB := ihb i j h hj eu'
      by_cases q : B = A
      · exact q ▸ dB
      · exact F.step A B i j (.inr (.inl ⟨C, r, dc⟩)) q h hj dB
    have pu : 0 < u.length := List.length_pos.mpr hu
    have pv : 0 < v.length := List.length_pos.mpr hv
    exact F.bin A B C i (i + u.length) j r (by omega) (by omega) hj
      (ihb i _ (by omega) (by omega) eu) (ihc _ j (by omega) hj ev)

theorem switch (p : Nat → Prop) (h0 : ¬ p 0) : ∀ n, p n → ∃ m, m < n ∧ p (m+1) ∧ ¬ p m := by
  intro n
  induction n with
  | zero => intro h; exact absurd h h0
  | succ n ih =>
    intro h
    by_cases q : p n
    · obtain ⟨m, hm, a, b⟩ := ih q
      exact ⟨m, by omega, a, b⟩
    · exact ⟨n, by omega, h, q⟩

theorem step_gen {A B u} (h : Step G A B) (d : Gen G B u) : Gen G A u := by
  rcases h with h | ⟨C, h, e⟩ | ⟨C, h, e⟩
  · exact .unit h d
  · have := Gen.bin h d e; rwa [List.append_nil] at this
  · exact Gen.bin h e d

/-- Lemma 4 of the paper: with support clauses, every true `D` is derivable. -/
theorem sup_sound {alts rank s} (L : Lists G alts) (ac : Acyclic G rank)
    (S : Sup w alts s) (A : Fin k) (i j : Nat) (h : i < j) (hj : j ≤ w.length)
    (d : s.D A i j) : Gen G A (slice w i j) := by
  obtain ⟨m, hm, on, off⟩ :=
    switch (s.P A i j) (S.p0 A i j h hj) _ (S.top A i j h hj d)
  have get : (alts A i j)[m]? = some ((alts A i j)[m]) := List.getElem?_eq_getElem hm
  have legal := (L A i j _).mp (List.getElem_mem hm)
  cases e : (alts A i j)[m] with
  | term c =>
    rw [e] at get legal
    obtain ⟨r, q⟩ := legal
    subst q
    rw [slice_one w (S.term A i _ m c h hj get on off)]
    exact .term r
  | step B =>
    rw [e] at get legal
    obtain ⟨st, ne⟩ := legal
    have lt := ac A B st ne
    exact step_gen G st
      (sup_sound L ac S B i j h hj (S.step A i j m B h hj get on off))
  | bin B C x =>
    rw [e] at get legal
    obtain ⟨r, a, b⟩ := legal
    have l := sup_sound L ac S B i x a (by omega) (S.binl A i j m B C x h hj get on off)
    have rr := sup_sound L ac S C x j b hj (S.binr A i j m B C x h hj get on off)
    rw [← slice_append w (i := i) (m := x) (j := j) (by omega) (by omega)]
    exact .bin r l rr
termination_by (j - i, rank A)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; assumption)
    | (apply Prod.Lex.left; omega)

def Holds (i j : Nat) : Alt k → Prop
  | .term c => w[i]? = some c
  | .step B => Gen G B (slice w i j)
  | .bin B C x => Gen G B (slice w i x) ∧ Gen G C (slice w x j)

/-- Every derivable nonempty span has a justification among the alternatives. -/
theorem invert {A u} (d : Gen G A u) : ∀ i j, i < j → j ≤ w.length → u = slice w i j →
    ∃ a, Legal G A i j a ∧ Holds G w i j a := by
  induction d with
  | eps _ =>
    intro i j h hj e
    have := congrArg List.length e
    rw [slice_length w (by omega) hj] at this; simp at this; omega
  | @term A c r =>
    intro i j h hj e
    have len := congrArg List.length e
    rw [slice_length w (by omega) hj] at len; simp at len
    have : j = i + 1 := by omega
    subst this
    refine ⟨.term c, ⟨r, rfl⟩, ?_⟩
    have q : (slice w i (i+1))[0]? = some c := by rw [← e]; rfl
    show w[i]? = some c
    refine And.right (a := 0 < i + 1 - i) ?_
    simpa [slice, List.getElem?_take, List.getElem?_drop] using q
  | @unit A B u r db ih =>
    intro i j h hj e
    by_cases q : B = A
    · exact q ▸ ih i j h hj e
    · exact ⟨.step B, ⟨.inl r, q⟩, by simp only [Holds, ← e]; exact db⟩
  | @bin A B C u v r db dc ihb ihc =>
    intro i j h hj e
    obtain ⟨eu, ev, hm⟩ := split_slice w (by omega) hj e
    have len := congrArg List.length e
    rw [List.length_append, slice_length w (by omega) hj] at len
    by_cases hu : u = []
    · subst hu
      have ev' : v = slice w i j := by simpa using e
      by_cases q : C = A
      · exact q ▸ ihc i j h hj ev'
      · exact ⟨.step C, ⟨.inr (.inr ⟨B, r, db⟩), q⟩, by simp only [Holds, ← ev']; exact dc⟩
    by_cases hv : v = []
    · subst hv
      have eu' : u = slice w i j := by simpa using e
      by_cases q : B = A
      · exact q ▸ ihb i j h hj eu'
      · exact ⟨.step B, ⟨.inr (.inl ⟨C, r, dc⟩), q⟩, by simp only [Holds, ← eu']; exact db⟩
    have pu : 0 < u.length := List.length_pos.mpr hu
    have pv : 0 < v.length := List.length_pos.mpr hv
    refine ⟨.bin B C (i + u.length), ⟨r, by omega, by omega⟩, ?_, ?_⟩
    · rw [← eu]; exact db
    · rw [← ev]; exact dc

/-- A model of both halves always exists (no acyclicity needed). -/
def model (alts : Fin k → Nat → Nat → List (Alt k)) : Asg k :=
  { D := fun A i j => Gen G A (slice w i j)
    P := fun A i j m => ∃ n, n < m ∧ ∃ a, (alts A i j)[n]? = some a ∧ Holds G w i j a }

theorem model_sat {alts} (L : Lists G alts) :
    Fwd G w (model G w alts) ∧ Sup w alts (model G w alts) := by
  have pick : ∀ A i j m a, (alts A i j)[m]? = some a →
      (model G w alts).P A i j (m+1) → ¬ (model G w alts).P A i j m → Holds G w i j a := by
    intro A i j m a g ⟨n, hn, b, gb, hb⟩ off
    by_cases q : n < m
    · exact absurd ⟨n, q, b, gb, hb⟩ off
    · have : n = m := by omega
      subst this; rw [g] at gb; cases gb; exact hb
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro A c i r h
      show Gen G A (slice w i (i+1))
      rw [slice_one w h]; exact .term r
    · intro A B i j st _ _ _ d; exact step_gen G st d
    · intro A B C i m j r a b _ l rr
      show Gen G A (slice w i j)
      rw [← slice_append w (i := i) (m := m) (j := j) (by omega) (by omega)]
      exact .bin r l rr
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A i j _ _ ⟨n, hn, _⟩; omega
    · intro A i j h hj d
      obtain ⟨a, legal, holds⟩ := invert G w d i j h hj rfl
      obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.mp ((L A i j a).mpr legal)
      exact ⟨n, hn, a, by rw [List.getElem?_eq_getElem hn, e], holds⟩
    · intro A i j m c _ _ g on off; exact pick A i j m _ g on off
    · intro A i j m B _ _ g on off; exact pick A i j m _ g on off
    · intro A i j m B C x _ _ g on off; exact (pick A i j m _ g on off).1
    · intro A i j m B C x _ _ g on off; exact (pick A i j m _ g on off).2

-- A list of alternatives exists.
def termOf : Rhs k → Option (Alt k)
  | .term c => some (.term c)
  | _ => none
def binsOf (j : Nat) : Rhs k → List (Alt k)
  | .bin B C => (List.range j).map (.bin B C)
  | _ => []

open Classical in
noncomputable def allAlts : Fin k → Nat → Nat → List (Alt k) := fun A i j =>
  ((G A).filterMap termOf ++ (List.finRange k).map Alt.step ++ (G A).flatMap (binsOf j)).filter
    (fun a => decide (Legal G A i j a))

open Classical in
theorem allAlts_lists : Lists G (allAlts G) := by
  intro A i j a
  simp only [allAlts, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  intro h
  simp only [List.mem_append, List.mem_filterMap, List.mem_map, List.mem_flatMap]
  cases a with
  | term c => exact .inl (.inl ⟨_, h.1, rfl⟩)
  | step B =>
    exact .inl (.inr ⟨B, List.mem_iff_getElem.mpr ⟨B.val, by simp, by simp [List.finRange]⟩, rfl⟩)
  | bin B C m =>
    refine .inr ⟨_, h.1, ?_⟩
    simp only [binsOf, List.mem_map, List.mem_range]
    exact ⟨m, h.2.2, rfl⟩

/-! ## What the SAT solver is asked, for a word of length n >= 1 -/

theorem slice_all : slice w 0 w.length = w := by simp [slice]

theorem in_language {alts rank} (L : Lists G alts) (ac : Acyclic G rank) (S0 : Fin k)
    (h : 0 < w.length) :
    (∃ s, Sup w alts s ∧ s.D S0 0 w.length) ↔ Gen G S0 w := by
  constructor
  · rintro ⟨s, S, d⟩
    have := sup_sound G w L ac S S0 0 _ h (Nat.le_refl _) d
    rwa [slice_all] at this
  · intro d
    exact ⟨_, (model_sat G w L).2, by simp only [model, slice_all]; exact d⟩

theorem not_in_language {alts} (L : Lists G alts) (S0 : Fin k) (h : 0 < w.length) :
    (∃ s, Fwd G w s ∧ ¬ s.D S0 0 w.length) ↔ ¬ Gen G S0 w := by
  constructor
  · rintro ⟨s, F, nd⟩ d
    exact nd (fwd_complete G w F d 0 _ h (Nat.le_refl _) (slice_all w).symm)
  · intro nd
    exact ⟨_, (model_sat G w L).1, by simp only [model, slice_all]; exact nd⟩

/-- Bounded inclusion: satisfiable exactly when some word of length n is in L(G1) \ L(G2).
    Swapping or combining the two halves gives universality, intersection, equivalence. -/
theorem counterexample_to_inclusion {k2 : Nat} (G2 : Fin k2 → List (Rhs k2))
    {a1 rank a2} (L1 : Lists G a1) (ac : Acyclic G rank) (L2 : Lists G2 a2)
    (S1 : Fin k) (S2 : Fin k2) (n : Nat) (hn : 0 < n) :
    (∃ u : List Char, u.length = n ∧ (∃ s, Sup u a1 s ∧ s.D S1 0 u.length)
        ∧ (∃ t, Fwd G2 u t ∧ ¬ t.D S2 0 u.length))
    ↔ ∃ u : List Char, u.length = n ∧ Gen G S1 u ∧ ¬ Gen G2 S2 u := by
  constructor <;> rintro ⟨u, len, a, b⟩ <;> refine ⟨u, len, ?_, ?_⟩
  · exact (in_language G u L1 ac S1 (by omega)).mp a
  · exact (not_in_language G2 u L2 S2 (by omega)).mp b
  · exact (in_language G u L1 ac S1 (by omega)).mpr a
  · exact (not_in_language G2 u L2 S2 (by omega)).mpr b

#print axioms in_language
#print axioms not_in_language
#print axioms counterexample_to_inclusion
#print axioms allAlts_lists
end CFG
