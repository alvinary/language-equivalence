/- Medeiros, Mascarenhas, Ierusalimschy, "Left recursion in PEGs" (bounded left recursion)
   = a finite clause theory.  Lean 4.15, no Mathlib.  Check: lean BoundedLR.lean -/
namespace BLR

abbrev Res := Option Nat            -- none = fail, some j = match ending at j

inductive Expr (k : Nat) where
  | eps | chr (c : Char) | nt (A : Fin k)
  | seq (a b : Expr k) | alt (a b : Expr k) | star (a : Expr k) | not (a : Expr k)

variable {k : Nat} (P : Fin k → Expr k) (input : List Char)

/-! ## 1. The paper's natural semantics -/

/-- Memo table L, keyed by nonterminal and subject (= start position). -/
abbrev Table (k : Nat) := Fin k → Nat → Option Res

def upd (L : Table k) (A : Fin k) (i : Nat) (v : Res) : Table k :=
  fun B j => if B = A ∧ j = i then some v else L B j

inductive Judg (k : Nat) where
  | ex (e : Expr k) (i : Nat)                 -- the PEG relation
  | inc (A : Fin k) (i : Nat) (j : Nat)       -- the INC relation, current end j

inductive D : Table k → Judg k → Res → Prop where
  | eps {L i} : D L (.ex .eps i) (some i)
  | chr_ok {L i c} : input[i]? = some c → D L (.ex (.chr c) i) (some (i+1))
  | chr_no {L i c} : input[i]? ≠ some c → D L (.ex (.chr c) i) none
  | con_ok {L a b i j r} : D L (.ex a i) (some j) → D L (.ex b j) r → D L (.ex (.seq a b) i) r
  | con_no {L a b i} : D L (.ex a i) none → D L (.ex (.seq a b) i) none
  | ord_l {L a b i j} : D L (.ex a i) (some j) → D L (.ex (.alt a b) i) (some j)
  | ord_r {L a b i r} : D L (.ex a i) none → D L (.ex b i) r → D L (.ex (.alt a b) i) r
  | not_ok {L a i} : D L (.ex a i) none → D L (.ex (.not a) i) (some i)
  | not_no {L a i j} : D L (.ex a i) (some j) → D L (.ex (.not a) i) none
  | rep1 {L a i} : D L (.ex a i) none → D L (.ex (.star a) i) (some i)
  | rep2 {L a i j r} : D L (.ex a i) (some j) → j ≠ i → D L (.ex (.star a) j) r →
      D L (.ex (.star a) i) r
  | rep3 {L a i} : D L (.ex a i) (some i) → D L (.ex (.star a) i) (some i)
  | lvar1 {L A i j r} : L A i = none → D (upd L A i none) (.ex (P A) i) (some j) →
      D (upd L A i (some j)) (.inc A i j) r → D L (.ex (.nt A) i) r
  | lvar2 {L A i} : L A i = none → D (upd L A i none) (.ex (P A) i) none →
      D L (.ex (.nt A) i) none
  | lvar34 {L A i v} : L A i = some v → D L (.ex (.nt A) i) v
  | inc1 {L A i j m r} : D L (.ex (P A) i) (some m) → j < m →
      D (upd L A i (some m)) (.inc A i m) r → D L (.inc A i j) r
  | inc2 {L A i j} : D L (.ex (P A) i) none → D L (.inc A i j) (some j)
  | inc3 {L A i j m} : D L (.ex (P A) i) (some m) → ¬ j < m → D L (.inc A i j) (some j)

/-! ## 2. The same thing as a total function -/

/-- The part of L that is about the current position. -/
abbrev Ctx (k : Nat) := Fin k → Option Res
def empty : Ctx k := fun _ => none
def set (C : Ctx k) (A : Fin k) (v : Res) : Ctx k := fun B => if B = A then some v else C B

def rk : Res → Nat
  | none => 0
  | some j => j + 1

def iter (f : Res → Res) (cur : Res) : Nat → Res
  | 0 => cur
  | g+1 => if rk cur < rk (f cur) then iter f (f cur) g else cur

def free (C : Ctx k) : Nat := (List.finRange k).countP fun B => (C B).isNone

theorem countP_lt {α} (p q : α → Bool) (x : α) (l : List α) (hx : x ∈ l)
    (hp : p x = true) (hq : q x = false) (mono : ∀ y, q y = true → p y = true) :
    l.countP q < l.countP p := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    have le : ys.countP q ≤ ys.countP p := List.countP_mono_left fun a _ h => mono a h
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hx with h | h
    · subst h; simp [hp, hq]; omega
    · have := ih h
      cases e : q y
      · simp; omega
      · simp [mono y e]; omega

theorem free_set {C : Ctx k} {A : Fin k} (h : C A = none) (v : Res) :
    free (set C A v) < free C := by
  apply countP_lt _ _ A
  · exact List.mem_iff_getElem.mpr ⟨A.val, by simp, by simp [List.finRange]⟩
  · simp [h]
  · simp [set]
  · intro y hy
    simp only [set] at hy
    split at hy
    · simp at hy
    · exact hy

def ev (i : Nat) (C : Ctx k) (e : Expr k) : Res :=
  match e with
  | .eps => some i
  | .chr c => if input[i]? = some c then some (i+1) else none
  | .nt A =>
      match _h : C A with
      | some v => v
      | none => iter (fun v => ev i (set C A v) (P A)) none (input.length + 2)
  | .seq a b =>
      match ev i C a with
      | none => none
      | some j =>
          if j = i then ev i C b
          else if _h : i < j ∧ j ≤ input.length then ev j empty b else none
  | .alt a b =>
      match ev i C a with
      | none => ev i C b
      | some j => some j
  | .star a =>
      match ev i C a with
      | none => some i
      | some j => if _h : i < j ∧ j ≤ input.length then ev j empty (.star a) else some i
  | .not a =>
      match ev i C a with
      | none => some i
      | some _ => none
termination_by (input.length - i, free C, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; apply Prod.Lex.left; exact free_set _h _)
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; omega)

/-- value lies inside the input, at or after i -/
def InR (i : Nat) (v : Res) : Prop := ∀ j, v = some j → i ≤ j ∧ j ≤ input.length
def Ok (i : Nat) (C : Ctx k) : Prop := ∀ A v, C A = some v → InR input i v

theorem inR_none (i) : InR input i none := by intro j h; cases h
theorem inR_self {i} (h : i ≤ input.length) : InR input i (some i) := by
  intro j e; cases e; omega
theorem ok_empty (i) : Ok input i (empty : Ctx k) := by intro A v h; cases h
theorem ok_set {i} {C : Ctx k} {A v} (hC : Ok input i C) (hv : InR input i v) :
    Ok input i (set C A v) := by
  intro B w h
  simp only [set] at h
  split at h
  · cases h; exact hv
  · exact hC B w h
theorem rk_le {i v} (h : InR input i v) : rk v ≤ input.length + 1 := by
  cases v with
  | none => simp [rk]
  | some j => have := (h j rfl).2; simp [rk]; omega

theorem iter_inR {i f} (hf : ∀ v, InR input i v → InR input i (f v)) :
    ∀ g cur, InR input i cur → InR input i (iter f cur g) := by
  intro g
  induction g with
  | zero => intro cur h; exact h
  | succ g ih =>
    intro cur h
    simp only [iter]
    split
    · exact ih _ (hf _ h)
    · exact h

theorem iter_more {i f} (hf : ∀ v, InR input i v → InR input i (f v)) :
    ∀ g cur, InR input i cur → input.length + 2 ≤ g + rk cur → iter f cur (g+1) = iter f cur g := by
  intro g
  induction g with
  | zero => intro cur h hg; have := rk_le input h; omega
  | succ g ih =>
    intro cur h hg
    rw [iter]
    conv => rhs; rw [iter]
    split
    next lt => exact ih _ (hf _ h) (by omega)
    next => rfl

/-- With `n+2` steps the loop always reaches its stopping point. -/
theorem iter_unfold {i f} (hf : ∀ v, InR input i v → InR input i (f v)) (cur : Res)
    (h : InR input i cur) :
    iter f cur (input.length+2) =
      if rk cur < rk (f cur) then iter f (f cur) (input.length+2) else cur := by
  rw [← iter_more input hf _ cur h (by omega), iter]

theorem ev_inR (i : Nat) (C : Ctx k) (e : Expr k) (hi : i ≤ input.length) (hC : Ok input i C) :
    InR input i (ev P input i C e) := by
  rw [ev.eq_def]
  cases e with
  | eps => exact inR_self input hi
  | chr c =>
    dsimp only
    split
    next hc =>
      have : i < input.length := by
        rcases Nat.lt_or_ge i input.length with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none h'] at hc; cases hc
      intro j e; cases e; omega
    next => exact inR_none _ _
  | nt A =>
    dsimp only
    split
    next v h => exact hC A v h
    next h =>
      refine iter_inR input (fun v hv => ?_) _ _ (inR_none _ _)
      have := free_set h v
      exact ev_inR i (set C A v) (P A) hi (ok_set input hC hv)
  | seq a b =>
    dsimp only
    split
    next => exact inR_none _ _
    next j h =>
      split
      next => exact ev_inR i C b hi hC
      next =>
        split
        next hj =>
          intro m hm
          have := ev_inR j empty b hj.2 (ok_empty input j) m hm
          omega
        next => exact inR_none _ _
  | alt a b =>
    dsimp only
    split
    next => exact ev_inR i C b hi hC
    next j h =>
      have := ev_inR i C a hi hC
      rw [h] at this; exact this
  | star a =>
    dsimp only
    split
    next => exact inR_self input hi
    next j h =>
      split
      next hj =>
        intro m hm
        have := ev_inR j empty (.star a) hj.2 (ok_empty input j) m hm
        omega
      next => exact inR_self input hi
  | not a =>
    dsimp only
    split
    next => exact inR_self input hi
    next => exact inR_none _ _
termination_by (input.length - i, free C, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; omega)

theorem body_inR (i : Nat) (C : Ctx k) (A : Fin k) (hi : i ≤ input.length) (hC : Ok input i C) :
    ∀ v, InR input i v → InR input i (ev P input i (set C A v) (P A)) :=
  fun _ hv => ev_inR P input i _ _ hi (ok_set input hC hv)

/-! ## 3. Paper derivations  <->  ev -/

def Agree (L : Table k) (i : Nat) (C : Ctx k) : Prop :=
  (∀ A, L A i = C A) ∧ (∀ A j, i < j → L A j = none)

theorem agree_later {L : Table k} {i j C} (h : Agree L i C) (hij : i < j) :
    Agree L j empty :=
  ⟨fun A => h.2 A j hij, fun A m hm => h.2 A m (by omega)⟩

theorem agree_upd {L : Table k} {i C} (h : Agree L i C) (A v) :
    Agree (upd L A i v) i (set C A v) := by
  constructor
  · intro B; simp [upd, set, h.1]
  · intro B j hj
    have : j ≠ i := by omega
    simp [upd, this, h.2 B j hj]

def Spec (i : Nat) (C : Ctx k) : Judg k → Res → Prop
  | .ex e _, r => r = ev P input i C e
  | .inc A _ j, r => C A = some (some j) →
      r = iter (fun v => ev P input i (set C A v) (P A)) (some j) (input.length+2)

def pos : Judg k → Nat
  | .ex _ i => i
  | .inc _ i _ => i

theorem set_set (C : Ctx k) (A v w) : set (set C A v) A w = set C A w := by
  funext B; simp only [set]; split <;> rfl
theorem set_self {C : Ctx k} {A v} (h : C A = some v) : set C A v = C := by
  funext B; simp only [set]; split
  next e => rw [e, h]
  next => rfl

theorem sound {L J r} (d : D P input L J r) :
    ∀ C, Agree L (pos J) C → pos J ≤ input.length → Ok input (pos J) C →
      Spec P input (pos J) C J r := by
  induction d with
  | eps => intro C _ _ _; simp [Spec, ev, pos]
  | chr_ok h => intro C _ _ _; simp [Spec, ev, pos, h]
  | chr_no h => intro C _ _ _; simp [Spec, ev, pos, h]
  | @con_ok L a b i j r _ _ iha ihb =>
    intro C ag hi ok
    simp only [pos] at *
    have ea : some j = ev P input i C a := iha C ag hi ok
    have rj := ev_inR P input i C a hi ok j ea.symm
    simp only [Spec]
    rw [ev, ← ea]; dsimp only
    split
    next e => subst e; exact ihb C ag hi ok
    next ne =>
      have hij : i < j := by omega
      rw [dif_pos ⟨hij, rj.2⟩]
      exact ihb empty (agree_later ag hij) rj.2 (ok_empty input j)
  | con_no _ iha =>
    intro C ag hi ok
    have ea := iha C ag hi ok
    simp only [Spec, pos] at *
    rw [ev, ← ea]
  | ord_l _ iha =>
    intro C ag hi ok
    have ea := iha C ag hi ok
    simp only [Spec, pos] at *
    rw [ev, ← ea]
  | ord_r _ _ iha ihb =>
    intro C ag hi ok
    have ea := iha C ag hi ok
    have eb := ihb C ag hi ok
    simp only [Spec, pos] at *
    rw [ev, ← ea]; exact eb
  | not_ok _ iha =>
    intro C ag hi ok
    have ea := iha C ag hi ok
    simp only [Spec, pos] at *
    rw [ev, ← ea]
  | not_no _ iha =>
    intro C ag hi ok
    have ea := iha C ag hi ok
    simp only [Spec, pos] at *
    rw [ev, ← ea]
  | rep1 _ iha =>
    intro C ag hi ok
    have ea := iha C ag hi ok
    simp only [Spec, pos] at *
    rw [ev, ← ea]
  | @rep2 L a i j r _ ne _ iha ihs =>
    intro C ag hi ok
    simp only [pos] at *
    have ea : some j = ev P input i C a := iha C ag hi ok
    have rj := ev_inR P input i C a hi ok j ea.symm
    have hij : i < j := by omega
    simp only [Spec]
    rw [ev, ← ea]; dsimp only
    rw [dif_pos ⟨hij, rj.2⟩]
    exact ihs empty (agree_later ag hij) rj.2 (ok_empty input j)
  | rep3 _ iha =>
    intro C ag hi ok
    have ea := iha C ag hi ok
    simp only [Spec, pos] at *
    rw [ev, ← ea]; dsimp only
    rw [dif_neg (by omega)]
  | @lvar1 L A i j r h _ _ ihb ihi =>
    intro C ag hi ok
    simp only [pos] at *
    have hC : C A = none := by rw [← ag.1]; exact h
    have eb : some j = ev P input i (set C A none) (P A) :=
      ihb _ (agree_upd ag A none) hi (ok_set input ok (inR_none _ _))
    have rj : InR input i (some j) := by
      rw [eb]; exact body_inR P input i C A hi ok _ (inR_none _ _)
    have ei := ihi _ (agree_upd ag A (some j)) hi (ok_set input ok rj)
    simp only [Spec, set_set] at ei ⊢
    have ei' := ei (by simp [set])
    rw [ev]
    split
    next v hv => rw [hC] at hv; cases hv
    next =>
      rw [iter_unfold input (body_inR P input i C A hi ok) none (inR_none _ _), ← eb,
        if_pos (by simp [rk])]
      exact ei'
  | @lvar2 L A i h _ ihb =>
    intro C ag hi ok
    simp only [pos] at *
    have hC : C A = none := by rw [← ag.1]; exact h
    have eb : none = ev P input i (set C A none) (P A) :=
      ihb _ (agree_upd ag A none) hi (ok_set input ok (inR_none _ _))
    simp only [Spec]
    rw [ev]
    split
    next v hv => rw [hC] at hv; cases hv
    next =>
      rw [iter_unfold input (body_inR P input i C A hi ok) none (inR_none _ _), ← eb,
        if_neg (by simp [rk])]
  | @lvar34 L A i v h =>
    intro C ag _ _
    simp only [Spec, pos] at *
    have hC : C A = some v := by rw [← ag.1]; exact h
    rw [ev]
    split
    next w hw => rw [hC] at hw; cases hw; rfl
    next hn => rw [hC] at hn; cases hn
  | @inc1 L A i j m r _ lt _ ihb ihi =>
    intro C ag hi ok
    simp only [pos, Spec] at *
    intro hC
    have eb : some m = ev P input i C (P A) := ihb C ag hi ok
    have rm := ev_inR P input i C (P A) hi ok
    rw [← eb] at rm
    have rj : InR input i (some j) := ok A _ hC
    have ei := ihi _ (agree_upd ag A (some m)) hi (ok_set input ok rm) (by simp [set])
    simp only [set_set] at ei
    have f : ∀ v, InR input i v → InR input i (ev P input i (set C A v) (P A)) :=
      body_inR P input i C A hi ok
    rw [iter_unfold input f (some j) rj]
    simp only [set_self hC, ← eb]
    rw [if_pos (by simp [rk]; omega)]
    exact ei
  | @inc2 L A i j _ ihb =>
    intro C ag hi ok
    simp only [pos, Spec] at *
    intro hC
    have eb : none = ev P input i C (P A) := ihb C ag hi ok
    rw [iter_unfold input (body_inR P input i C A hi ok) (some j) (ok A _ hC)]
    simp only [set_self hC, ← eb]
    rw [if_neg (by simp [rk])]
  | @inc3 L A i j m _ nlt ihb =>
    intro C ag hi ok
    simp only [pos, Spec] at *
    intro hC
    have eb : some m = ev P input i C (P A) := ihb C ag hi ok
    rw [iter_unfold input (body_inR P input i C A hi ok) (some j) (ok A _ hC)]
    simp only [set_self hC, ← eb]
    rw [if_neg (by simp [rk]; omega)]

/-- The paper's INC relation computes `iter`. -/
theorem inc_exists {L : Table k} {i C A} (ag : Agree L i C) (hi : i ≤ input.length)
    (ok : Ok input i C)
    (body : ∀ (L' : Table k) v, InR input i v → Agree L' i (set C A v) →
      D P input L' (.ex (P A) i) (ev P input i (set C A v) (P A))) :
    ∀ j, InR input i (some j) →
      D P input (upd L A i (some j)) (.inc A i j)
        (iter (fun v => ev P input i (set C A v) (P A)) (some j) (input.length+2)) := by
  intro j
  generalize hn : input.length - j = n
  induction n using Nat.strongRecOn generalizing j L with
  | _ n ih =>
    intro rj
    have f := body_inR P input i C A hi ok
    have d := body (upd L A i (some j)) (some j) rj (agree_upd ag A (some j))
    have rb := f (some j) rj
    rw [iter_unfold input f (some j) rj]
    cases e : ev P input i (set C A (some j)) (P A) with
    | none =>
      rw [e] at d
      rw [if_neg (by simp [rk])]
      exact .inc2 d
    | some m =>
      rw [e] at d rb
      have hm := rb m rfl
      split
      next lt =>
        have lt' : j < m := by simp [rk] at lt; omega
        refine .inc1 d lt' ?_
        have ag' : Agree (upd L A i (some j)) i (set C A (some j)) := agree_upd ag A (some j)
        have g := ih (input.length - m) (by omega) (L := L) ag m rfl rb
        have same : upd (upd L A i (some j)) A i (some m) = upd L A i (some m) := by
          funext B q; simp only [upd]; split <;> rfl
        rw [same]; exact g
      next nlt =>
        have : ¬ j < m := by simp [rk] at nlt; omega
        exact .inc3 d this

theorem complete (i : Nat) (C : Ctx k) (e : Expr k) (L : Table k)
    (ag : Agree L i C) (hi : i ≤ input.length) (ok : Ok input i C) :
    D P input L (.ex e i) (ev P input i C e) := by
  rw [ev.eq_def]
  cases e with
  | eps => exact .eps
  | chr c =>
    dsimp only
    split
    next h => exact .chr_ok h
    next h => exact .chr_no h
  | nt A =>
    dsimp only
    split
    next v h => exact .lvar34 (by rw [ag.1]; exact h)
    next h =>
      have hL : L A i = none := by rw [ag.1]; exact h
      have f := body_inR P input i C A hi ok
      have body : ∀ (L' : Table k) v, InR input i v → Agree L' i (set C A v) →
          D P input L' (.ex (P A) i) (ev P input i (set C A v) (P A)) := by
        intro L' v hv ag'
        have := free_set h v
        exact complete i (set C A v) (P A) L' ag' hi (ok_set input ok hv)
      have d0 := body _ none (inR_none _ _) (agree_upd ag A none)
      rw [iter_unfold input f none (inR_none _ _)]
      cases e : ev P input i (set C A none) (P A) with
      | none =>
        rw [e] at d0
        rw [if_neg (by simp [rk])]
        exact .lvar2 hL d0
      | some j =>
        rw [e] at d0
        have rj := f none (inR_none _ _)
        rw [e] at rj
        rw [if_pos (by simp [rk])]
        exact .lvar1 hL d0 (inc_exists P input ag hi ok body j rj)
  | seq a b =>
    dsimp only
    have da := complete i C a L ag hi ok
    have ra := ev_inR P input i C a hi ok
    split
    next h => rw [h] at da; exact .con_no da
    next j h =>
      rw [h] at da
      have rj := ra j h
      split
      next e => rw [e] at da; exact .con_ok da (complete i C b L ag hi ok)
      next ne =>
        have hij : i < j := by omega
        rw [dif_pos ⟨hij, rj.2⟩]
        exact .con_ok da (complete j empty b L (agree_later ag hij) rj.2 (ok_empty input j))
  | alt a b =>
    dsimp only
    have da := complete i C a L ag hi ok
    split
    next h => rw [h] at da; exact .ord_r da (complete i C b L ag hi ok)
    next j h => rw [h] at da; exact .ord_l da
  | star a =>
    dsimp only
    have da := complete i C a L ag hi ok
    have ra := ev_inR P input i C a hi ok
    split
    next h => rw [h] at da; exact .rep1 da
    next j h =>
      rw [h] at da
      have rj := ra j h
      split
      next hj =>
        exact .rep2 da (by omega)
          (complete j empty (.star a) L (agree_later ag hj.1) hj.2 (ok_empty input j))
      next hj =>
        have : j = i := by omega
        subst this; exact .rep3 da
  | not a =>
    dsimp only
    have da := complete i C a L ag hi ok
    split
    next h => rw [h] at da; exact .not_ok da
    next j h => rw [h] at da; exact .not_no da
termination_by (input.length - i, free C, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; omega)

/-! ## 4. The finite clause theory

Domain: expressions in a subterm/rule closed set S, i <= n, contexts Ok at i,
levels h <= n+2, values inside the input.  Each field is one clause. -/

structure Closed (S : Expr k → Prop) : Prop where
  nt : ∀ A, S (.nt A) → S (P A)
  seq : ∀ a b, S (.seq a b) → S a ∧ S b
  alt : ∀ a b, S (.alt a b) → S a ∧ S b
  star : ∀ a, S (.star a) → S a
  not : ∀ a, S (.not a) → S a

structure Asg (k : Nat) where
  Val : Expr k → Nat → Ctx k → Res → Prop
  Cur : Fin k → Nat → Ctx k → Nat → Res → Prop

structure Sat (S : Expr k → Prop) (s : Asg k) : Prop where
  eps : ∀ i C, i ≤ input.length → Ok input i C → S .eps → s.Val .eps i C (some i)
  chr_ok : ∀ c i C, i ≤ input.length → Ok input i C → S (.chr c) →
    input[i]? = some c → s.Val (.chr c) i C (some (i+1))
  chr_no : ∀ c i C, i ≤ input.length → Ok input i C → S (.chr c) →
    input[i]? ≠ some c → s.Val (.chr c) i C none
  hit : ∀ A i C v, i ≤ input.length → Ok input i C → S (.nt A) → C A = some v →
    s.Val (.nt A) i C v
  start : ∀ A i C, i ≤ input.length → Ok input i C → S (.nt A) → C A = none →
    s.Cur A i C 0 none
  grow : ∀ A i C h v w, i ≤ input.length → Ok input i C → S (.nt A) → C A = none →
    h < input.length + 2 → InR input i v → InR input i w →
    s.Cur A i C h v → s.Val (P A) i (set C A v) w → rk v < rk w → s.Cur A i C (h+1) w
  stop : ∀ A i C h v w, i ≤ input.length → Ok input i C → S (.nt A) → C A = none →
    h ≤ input.length + 2 → InR input i v → InR input i w →
    s.Cur A i C h v → s.Val (P A) i (set C A v) w → ¬ rk v < rk w → s.Val (.nt A) i C v
  seq_no : ∀ a b i C, i ≤ input.length → Ok input i C → S (.seq a b) →
    s.Val a i C none → s.Val (.seq a b) i C none
  seq_same : ∀ a b i C w, i ≤ input.length → Ok input i C → S (.seq a b) →
    InR input i w → s.Val a i C (some i) → s.Val b i C w → s.Val (.seq a b) i C w
  seq_later : ∀ a b i C j w, i ≤ input.length → Ok input i C → S (.seq a b) →
    i < j → j ≤ input.length → InR input i w →
    s.Val a i C (some j) → s.Val b j empty w → s.Val (.seq a b) i C w
  alt_l : ∀ a b i C j, i ≤ input.length → Ok input i C → S (.alt a b) →
    InR input i (some j) → s.Val a i C (some j) → s.Val (.alt a b) i C (some j)
  alt_r : ∀ a b i C w, i ≤ input.length → Ok input i C → S (.alt a b) →
    InR input i w → s.Val a i C none → s.Val b i C w → s.Val (.alt a b) i C w
  star_no : ∀ a i C, i ≤ input.length → Ok input i C → S (.star a) →
    s.Val a i C none → s.Val (.star a) i C (some i)
  star_eps : ∀ a i C, i ≤ input.length → Ok input i C → S (.star a) →
    s.Val a i C (some i) → s.Val (.star a) i C (some i)
  star_more : ∀ a i C j w, i ≤ input.length → Ok input i C → S (.star a) →
    i < j → j ≤ input.length → InR input i w →
    s.Val a i C (some j) → s.Val (.star a) j empty w → s.Val (.star a) i C w
  not_ok : ∀ a i C, i ≤ input.length → Ok input i C → S (.not a) →
    s.Val a i C none → s.Val (.not a) i C (some i)
  not_no : ∀ a i C j, i ≤ input.length → Ok input i C → S (.not a) →
    InR input i (some j) → s.Val a i C (some j) → s.Val (.not a) i C none
  uniq : ∀ e i C v w, i ≤ input.length → Ok input i C → S e → InR input i v → InR input i w →
    s.Val e i C v → s.Val e i C w → v = w

/-! ## 5. Every satisfying assignment computes `ev` -/

theorem forced {S} (cl : Closed P S) {s} (M : Sat P input S s)
    (i : Nat) (C : Ctx k) (e : Expr k) (hi : i ≤ input.length) (ok : Ok input i C) (he : S e) :
    s.Val e i C (ev P input i C e) := by
  match e, he with
  | .eps, he => rw [ev.eq_def]; exact M.eps i C hi ok he
  | .chr c, he =>
    rw [ev.eq_def]; dsimp only
    split
    next h => exact M.chr_ok c i C hi ok he h
    next h => exact M.chr_no c i C hi ok he h
  | .nt A, he =>
    rw [ev.eq_def]; dsimp only
    split
    next v h => exact M.hit A i C v hi ok he h
    next h =>
      have f := body_inR P input i C A hi ok
      have body : ∀ v, InR input i v →
          s.Val (P A) i (set C A v) (ev P input i (set C A v) (P A)) := by
        intro v hv
        have := free_set h v
        exact forced cl M i (set C A v) (P A) hi (ok_set input ok hv) (cl.nt A he)
      have loop : ∀ g l v, l + g = input.length + 2 → InR input i v → l ≤ rk v →
          s.Cur A i C l v →
          s.Val (.nt A) i C (iter (fun v => ev P input i (set C A v) (P A)) v g) := by
        intro g
        induction g with
        | zero =>
          intro l v hl rv hr _
          have := rk_le input rv
          omega
        | succ g ih =>
          intro l v hl rv hr cur
          have rw' := f v rv
          rw [iter]
          split
          next lt =>
            exact ih (l+1) _ (by omega) rw' (by omega)
              (M.grow A i C l v _ hi ok he h (by omega) rv rw' cur (body v rv) lt)
          next nlt => exact M.stop A i C l v _ hi ok he h (by omega) rv rw' cur (body v rv) nlt
      exact loop _ 0 none (by omega) (inR_none _ _) (Nat.zero_le _) (M.start A i C hi ok he h)
  | .seq a b, he =>
    have R := ev_inR P input i C (.seq a b) hi ok
    rw [ev.eq_def] at R ⊢
    dsimp only at R ⊢
    have sa := (cl.seq a b he).1
    have sb := (cl.seq a b he).2
    have va := forced cl M i C a hi ok sa
    have ra := ev_inR P input i C a hi ok
    split
    next h => rw [h] at va; exact M.seq_no a b i C hi ok he va
    next j h =>
      rw [h] at va R
      dsimp only at R
      have rj := ra j h
      split
      next e =>
        rw [if_pos e] at R
        rw [e] at va
        exact M.seq_same a b i C _ hi ok he R va (forced cl M i C b hi ok sb)
      next ne =>
        have hij : i < j := by omega
        rw [if_neg ne, dif_pos ⟨hij, rj.2⟩] at R
        rw [dif_pos ⟨hij, rj.2⟩]
        exact M.seq_later a b i C j _ hi ok he hij rj.2 R va
          (forced cl M j empty b rj.2 (ok_empty input j) sb)
  | .alt a b, he =>
    have R := ev_inR P input i C (.alt a b) hi ok
    rw [ev.eq_def] at R ⊢
    dsimp only at R ⊢
    have va := forced cl M i C a hi ok (cl.alt a b he).1
    split
    next h =>
      rw [h] at va R
      exact M.alt_r a b i C _ hi ok he R va (forced cl M i C b hi ok (cl.alt a b he).2)
    next j h =>
      rw [h] at va R
      exact M.alt_l a b i C j hi ok he R va
  | .star a, he =>
    have R := ev_inR P input i C (.star a) hi ok
    rw [ev.eq_def] at R ⊢
    dsimp only at R ⊢
    have va := forced cl M i C a hi ok (cl.star a he)
    have ra := ev_inR P input i C a hi ok
    split
    next h => rw [h] at va; exact M.star_no a i C hi ok he va
    next j h =>
      rw [h] at va R
      dsimp only at R
      have rj := ra j h
      split
      next hj =>
        rw [dif_pos hj] at R
        exact M.star_more a i C j _ hi ok he hj.1 hj.2 R va
          (forced cl M j empty (.star a) hj.2 (ok_empty input j) he)
      next hj =>
        have : j = i := by omega
        subst this; exact M.star_eps a j C hi ok he va
  | .not a, he =>
    rw [ev.eq_def]; dsimp only
    have va := forced cl M i C a hi ok (cl.not a he)
    have ra := ev_inR P input i C a hi ok
    split
    next h => rw [h] at va; exact M.not_ok a i C hi ok he va
    next j h => rw [h] at va; exact M.not_no a i C j hi ok he (h ▸ ra) va
termination_by (input.length - i, free C, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; omega)

/-! ## 6. A satisfying assignment always exists -/

def nth (f : Res → Res) : Nat → Res
  | 0 => none
  | h+1 => f (nth f h)

def model : Asg k :=
  { Val := fun e i C v => v = ev P input i C e
    Cur := fun A i C h v =>
      let f := fun v => ev P input i (set C A v) (P A)
      v = nth f h ∧ ∀ m, m < h → rk (nth f m) < rk (nth f (m+1)) }

theorem iter_nth {i f} (hf : ∀ v, InR input i v → InR input i (f v)) :
    ∀ h, (∀ m, m < h → rk (nth f m) < rk (nth f (m+1))) →
      InR input i (nth f h) ∧
      iter f none (input.length+2) = iter f (nth f h) (input.length+2) := by
  intro h
  induction h with
  | zero => intro _; exact ⟨inR_none _ _, rfl⟩
  | succ h ih =>
    intro up
    obtain ⟨r, e⟩ := ih fun m hm => up m (by omega)
    refine ⟨hf _ r, ?_⟩
    rw [e, iter_unfold input hf _ r, if_pos (by exact up h (by omega))]
    rfl

theorem model_sat (S) : Sat P input S (model P input) := by
  refine
    { eps := ?_, chr_ok := ?_, chr_no := ?_, hit := ?_, start := ?_, grow := ?_, stop := ?_,
      seq_no := ?_, seq_same := ?_, seq_later := ?_, alt_l := ?_, alt_r := ?_,
      star_no := ?_, star_eps := ?_, star_more := ?_, not_ok := ?_, not_no := ?_, uniq := ?_ }
  all_goals simp only [model]
  · intro i C _ _ _; simp [ev]
  · intro c i C _ _ _ h; simp [ev, h]
  · intro c i C _ _ _ h; simp [ev, h]
  · intro A i C v _ _ _ h
    rw [ev]
    split
    next w hw => rw [h] at hw; cases hw; rfl
    next hn => rw [h] at hn; cases hn
  · intro A i C _ _ _ _; exact ⟨rfl, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
  · intro A i C h v w _ _ _ _ _ _ _ hc hw lt
    obtain ⟨ev', up⟩ := hc
    have e1 : w = nth (fun v => ev P input i (set C A v) (P A)) (h+1) := by
      simp only [nth]; rw [← ev']; exact hw
    refine ⟨e1, fun m hm => ?_⟩
    by_cases q : m < h
    · exact up m q
    · have : m = h := by omega
      subst this; rw [← ev', ← e1]; exact lt
  · intro A i C h v w hi ok _ hC _ rv _ hc hw nlt
    obtain ⟨ev', up⟩ := hc
    have f := body_inR P input i C A hi ok
    obtain ⟨_, e⟩ := iter_nth input f h up
    rw [ev]
    split
    next u hu => rw [hC] at hu; cases hu
    next =>
      rw [e, ← ev', iter_unfold input f v rv, ← hw, if_neg nlt]
  · intro a b i C _ _ _ ha; rw [ev, ← ha]
  · intro a b i C w _ _ _ _ ha hb; rw [ev, ← ha]; simpa using hb
  · intro a b i C j w _ _ _ hij hj _ ha hb
    have : j ≠ i := by omega
    rw [ev, ← ha]; simp [this, hij, hj, hb]
  · intro a b i C j _ _ _ _ ha; rw [ev, ← ha]
  · intro a b i C w _ _ _ _ ha hb; rw [ev, ← ha]; exact hb
  · intro a i C _ _ _ ha; rw [ev, ← ha]
  · intro a i C _ _ _ ha; rw [ev, ← ha]; simp
  · intro a i C j w _ _ _ hij hj _ ha hb
    rw [ev, ← ha]; simp [hij, hj, hb]
  · intro a i C _ _ _ ha; rw [ev, ← ha]
  · intro a i C j _ _ _ _ ha; rw [ev, ← ha]
  · intro e i C v w _ _ _ _ _ hv hw; rw [hv, hw]

/-! ## 7. Main theorems: no assumptions about the grammar or about H -/

theorem agree0 : Agree (fun _ _ => none : Table k) 0 empty :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

/-- The paper gives exactly one result, and it is `ev`. -/
theorem paper_iff_ev (e : Expr k) (r : Res) :
    D P input (fun _ _ => none) (.ex e 0) r ↔ r = ev P input 0 empty e := by
  constructor
  · intro d
    exact sound P input d empty agree0 (Nat.zero_le _) (ok_empty input 0)
  · rintro rfl
    exact complete P input 0 empty e _ agree0 (Nat.zero_le _) (ok_empty input 0)

/-- In every satisfying assignment, `Val` is true of exactly the paper's result. -/
theorem theory_iff_paper {S} (cl : Closed P S) {s} (M : Sat P input S s)
    (e : Expr k) (he : S e) (r : Res) (hr : InR input 0 r) :
    s.Val e 0 empty r ↔ D P input (fun _ _ => none) (.ex e 0) r := by
  have F := forced P input cl M 0 empty e (Nat.zero_le _) (ok_empty input 0) he
  have R := ev_inR P input 0 empty e (Nat.zero_le _) (ok_empty input 0)
  rw [paper_iff_ev]
  constructor
  · intro h
    exact M.uniq e 0 empty _ _ (Nat.zero_le _) (ok_empty input 0) he hr R h F
  · rintro rfl; exact F

theorem satisfiable (S : Expr k → Prop) : ∃ s, Sat P input S s := ⟨_, model_sat P input S⟩

/-! ## Examples -/
def exE : Fin 1 → Expr 1 := fun _ =>
  .alt (.seq (.nt 0) (.seq (.chr '+') (.chr 'n'))) (.chr 'n')
#eval ev exE "n+n+n".toList 0 empty (.nt 0)        -- some 5
def exM : Fin 2 → Expr 2
  | 0 => .alt (.seq (.chr 'b') (.nt 1)) (.chr 'x')
  | 1 => .alt (.seq (.nt 1) (.nt 0)) (.seq (.not (.chr 'a')) (.not (.chr 'a')))
#eval ev exM "bb".toList 0 empty (.nt 0)

#print axioms paper_iff_ev
#print axioms theory_iff_paper
#print axioms satisfiable
end BLR