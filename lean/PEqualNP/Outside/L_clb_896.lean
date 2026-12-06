import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_896

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-! Wires of a gate list -/

def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

def V (x : List Bool) (gs : List Gate) (k : ℕ) : Bool := (W gs x).getD k false

theorem W_cons (g : Gate) (gs : List Gate) (x : List Bool) :
    W (g :: gs) x = W gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) := rfl

theorem W_length (gs : List Gate) : ∀ x : List Bool, (W gs x).length = x.length + gs.length := by
  induction gs with
  | nil => intro x; rfl
  | cons g gs ih =>
    intro x
    rw [W_cons, ih, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem W_keep (hs : List Gate) :
    ∀ (y : List Bool) (k : ℕ), k < y.length → (W hs y).getD k false = y.getD k false := by
  induction hs with
  | nil => intro y k _; rfl
  | cons g hs ih =>
    intro y k hk
    rw [W_cons, ih _ k (by rw [List.length_append]; omega), List.getD_append _ _ _ _ hk]

theorem W_append (gs hs : List Gate) (x : List Bool) : W (gs ++ hs) x = W hs (W gs x) := by
  unfold W
  rw [List.foldl_append]

theorem V_old (x : List Bool) (gs hs : List Gate) (k : ℕ) (hk : k < x.length + gs.length) :
    V x (gs ++ hs) k = V x gs k := by
  unfold V
  rw [W_append]
  exact W_keep hs _ k (by rw [W_length]; exact hk)

theorem V_new (x : List Bool) (gs : List Gate) (g : Gate) :
    V x (gs ++ [g]) (x.length + gs.length) = g.op.eval (g.inputs.map (V x gs)) := by
  unfold V
  rw [W_append]
  show ((W gs x) ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)]).getD _ false = _
  rw [List.getD_append_right _ _ _ _ (by rw [W_length]), W_length, Nat.sub_self]
  rfl

theorem V_input (x : List Bool) (gs : List Gate) (k : ℕ) (hk : k < x.length) :
    V x gs k = x.getD k false := W_keep gs x k hk

/-! Good gates and extensions of gate lists -/

def Good (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem good_and (l : List ℕ) (h : l.length ≤ 2) : Good ⟨GateOp.and, l⟩ :=
  ⟨Set.mem_insert _ _, h⟩

theorem good_or (l : List ℕ) (h : l.length ≤ 2) : Good ⟨GateOp.or, l⟩ :=
  ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), h⟩

def Extn (gs gs' : List Gate) (B : ℕ) : Prop :=
  ∃ extra : List Gate, gs' = gs ++ extra ∧ extra.length ≤ B ∧ ∀ g ∈ extra, Good g

theorem Extn.refl (gs : List Gate) : Extn gs gs 0 :=
  ⟨[], (List.append_nil gs).symm, le_rfl, by intro g hg; simp at hg⟩

theorem Extn.trans {a b c : List Gate} {B1 B2 : ℕ} (h1 : Extn a b B1) (h2 : Extn b c B2) :
    Extn a c (B1 + B2) := by
  obtain ⟨e1, rfl, hl1, hg1⟩ := h1
  obtain ⟨e2, rfl, hl2, hg2⟩ := h2
  refine ⟨e1 ++ e2, by rw [List.append_assoc], by rw [List.length_append]; omega, ?_⟩
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact hg1 g h
  · exact hg2 g h

theorem Extn.mono {a b : List Gate} {B B' : ℕ} (h : Extn a b B) (hB : B ≤ B') : Extn a b B' := by
  obtain ⟨e1, h1, hl1, hg1⟩ := h
  exact ⟨e1, h1, by omega, hg1⟩

theorem Extn.push (gs : List Gate) (g : Gate) (hg : Good g) : Extn gs (gs ++ [g]) 1 :=
  ⟨[g], rfl, le_rfl, by intro g' h'; rw [List.mem_singleton] at h'; rw [h']; exact hg⟩

theorem Extn.len {a b : List Gate} {B : ℕ} (h : Extn a b B) :
    a.length ≤ b.length ∧ b.length ≤ a.length + B := by
  obtain ⟨e1, rfl, hl1, _⟩ := h
  rw [List.length_append]
  omega

theorem Extn.val {a b : List Gate} {B : ℕ} (h : Extn a b B) (x : List Bool) (k : ℕ)
    (hk : k < x.length + a.length) : V x b k = V x a k := by
  obtain ⟨e1, rfl, _, _⟩ := h
  exact V_old x a e1 k hk

theorem Extn.good {a b : List Gate} {B : ℕ} (h : Extn a b B) (ha : ∀ g ∈ a, Good g) :
    ∀ g ∈ b, Good g := by
  obtain ⟨e1, rfl, _, hg1⟩ := h
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact ha g h
  · exact hg1 g h

/-! The conjunction part -/

def andBuild (n : ℕ) : List ℕ → List Gate → ℕ → List Gate × ℕ
  | [], gs, acc => (gs, acc)
  | j :: js, gs, acc => andBuild n js (gs ++ [⟨GateOp.and, [acc, j]⟩]) (n + gs.length)

theorem andBuild_cons (n j : ℕ) (js : List ℕ) (gs : List Gate) (acc : ℕ) :
    andBuild n (j :: js) gs acc
      = andBuild n js (gs ++ [⟨GateOp.and, [acc, j]⟩]) (n + gs.length) := rfl

theorem andBuild_spec (n : ℕ) : ∀ (js : List ℕ), (∀ j ∈ js, j < n) →
    ∀ (gs : List Gate) (acc : ℕ), acc < n + gs.length →
    Extn gs (andBuild n js gs acc).1 js.length ∧
    (andBuild n js gs acc).2 < n + (andBuild n js gs acc).1.length ∧
    ∀ x : List Bool, x.length = n →
      V x (andBuild n js gs acc).1 (andBuild n js gs acc).2
        = (V x gs acc && js.all (fun j => x.getD j false)) := by
  intro js
  induction js with
  | nil =>
    intro _ gs acc hacc
    refine ⟨Extn.refl gs, hacc, ?_⟩
    intro x _
    show V x gs acc = (V x gs acc && true)
    rw [Bool.and_true]
  | cons j js ih =>
    intro hjs gs acc hacc
    have hj : j < n := hjs j (List.mem_cons_self)
    have hE1 : Extn gs (gs ++ [⟨GateOp.and, [acc, j]⟩]) 1 :=
      Extn.push gs _ (good_and _ le_rfl)
    have hlen1 : (gs ++ [(⟨GateOp.and, [acc, j]⟩ : Gate)]).length = gs.length + 1 := by
      rw [List.length_append]
      rfl
    obtain ⟨hE2, hB2, hS2⟩ := ih (fun j' h => hjs j' (List.mem_cons_of_mem _ h))
      (gs ++ [⟨GateOp.and, [acc, j]⟩]) (n + gs.length) (by omega)
    rw [andBuild_cons]
    refine ⟨(hE1.trans hE2).mono (by rw [List.length_cons]; omega), hB2, ?_⟩
    intro x hx
    rw [hS2 x hx]
    subst hx
    rw [V_new]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
      Bool.and_true]
    rw [V_input x gs j hj, Bool.and_assoc]

/-! One term: a chain of and gates from its first variable, then one or gate -/

def termBuild (n : ℕ) : List ℕ → List Gate → ℕ → List Gate × ℕ
  | [], gs, res => (gs, res)
  | v :: rest, gs, res =>
    ((andBuild n rest gs v).1 ++ [⟨GateOp.or, [res, (andBuild n rest gs v).2]⟩],
      n + (andBuild n rest gs v).1.length)

theorem termBuild_cons (n v : ℕ) (rest : List ℕ) (gs : List Gate) (res : ℕ) :
    termBuild n (v :: rest) gs res
      = ((andBuild n rest gs v).1 ++ [⟨GateOp.or, [res, (andBuild n rest gs v).2]⟩],
        n + (andBuild n rest gs v).1.length) := rfl

theorem termBuild_spec (n v : ℕ) (rest : List ℕ) (hv : v < n) (hrest : ∀ j ∈ rest, j < n)
    (gs : List Gate) (res : ℕ) (hres : res < n + gs.length) :
    Extn gs (termBuild n (v :: rest) gs res).1 (rest.length + 1) ∧
    (termBuild n (v :: rest) gs res).2 < n + (termBuild n (v :: rest) gs res).1.length ∧
    ∀ x : List Bool, x.length = n →
      V x (termBuild n (v :: rest) gs res).1 (termBuild n (v :: rest) gs res).2
        = (V x gs res || (v :: rest).all (fun j => x.getD j false)) := by
  obtain ⟨hE, hB, hS⟩ := andBuild_spec n rest hrest gs v (by omega)
  rw [termBuild_cons]
  obtain ⟨a, ha⟩ : ∃ a, a = andBuild n rest gs v := ⟨_, rfl⟩
  rw [← ha] at hE hB hS ⊢
  have hlen := hE.len
  refine ⟨hE.trans (Extn.push a.1 _ (good_or _ le_rfl)), ?_, ?_⟩
  · dsimp only
    rw [List.length_append, List.length_singleton]
    omega
  · intro x hx
    dsimp only
    subst hx
    rw [V_new]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
      Bool.or_false]
    rw [hE.val x res (by omega), hS x rfl, V_input x gs v hv, List.all_cons]

/-! All terms -/

def allBuild (n : ℕ) : List (List ℕ) → List Gate → ℕ → List Gate × ℕ
  | [], gs, res => (gs, res)
  | T :: Ts, gs, res => allBuild n Ts (termBuild n T gs res).1 (termBuild n T gs res).2

theorem allBuild_cons (n : ℕ) (T : List ℕ) (Ts : List (List ℕ)) (gs : List Gate) (res : ℕ) :
    allBuild n (T :: Ts) gs res
      = allBuild n Ts (termBuild n T gs res).1 (termBuild n T gs res).2 := rfl

def TermOK (n : ℕ) (T : List ℕ) : Prop := T ≠ [] ∧ (∀ j ∈ T, j < n) ∧ T.length ≤ n

theorem allBuild_spec (n : ℕ) : ∀ (Ts : List (List ℕ)), (∀ T ∈ Ts, TermOK n T) →
    ∀ (gs : List Gate) (res : ℕ), res < n + gs.length →
    Extn gs (allBuild n Ts gs res).1 (Ts.length * n) ∧
    ∀ x : List Bool, x.length = n →
      V x (allBuild n Ts gs res).1 (allBuild n Ts gs res).2
        = (V x gs res || Ts.any (fun T => T.all (fun j => x.getD j false))) := by
  intro Ts
  induction Ts with
  | nil =>
    intro _ gs res _
    refine ⟨(Extn.refl gs).mono (Nat.zero_le _), ?_⟩
    intro x _
    show V x gs res = (V x gs res || false)
    rw [Bool.or_false]
  | cons T Ts ih =>
    intro hTs gs res hres
    obtain ⟨hne, hlt, hlen⟩ := hTs T (List.mem_cons_self)
    obtain ⟨v, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨hE1, hB1, hS1⟩ := termBuild_spec n v rest (hlt v (List.mem_cons_self))
      (fun j h => hlt j (List.mem_cons_of_mem _ h)) gs res hres
    obtain ⟨hE2, hS2⟩ := ih (fun T' h => hTs T' (List.mem_cons_of_mem _ h)) _ _ hB1
    rw [allBuild_cons]
    refine ⟨(hE1.trans hE2).mono ?_, ?_⟩
    · rw [List.length_cons] at hlen
      rw [List.length_cons, Nat.succ_mul Ts.length]
      omega
    · intro x hx
      rw [hS2 x hx, hS1 x hx, List.any_cons, Bool.or_assoc]

/-! From positions in Fin n to lists of wire indices -/

theorem getD_ofFn (n : ℕ) (x : Fin n → Bool) (i : Fin n) :
    (List.ofFn x).getD i.val false = x i := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]

def posL (n : ℕ) (q : Fin n → Bool) : List ℕ := ((List.finRange n).filter q).map Fin.val

theorem posL_lt (n : ℕ) (q : Fin n → Bool) : ∀ j ∈ posL n q, j < n := by
  intro j hj
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hj
  exact i.isLt

theorem posL_len (n : ℕ) (q : Fin n → Bool) : (posL n q).length ≤ n := by
  unfold posL
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [List.length_finRange])

theorem posL_all (n : ℕ) (q : Fin n → Bool) (x : Fin n → Bool) :
    (posL n q).all (fun j => (List.ofFn x).getD j false) = true
      ↔ ∀ i, q i = true → x i = true := by
  unfold posL
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have := h i.val (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, hi⟩, rfl⟩)
    rw [getD_ofFn] at this
    exact this
  · intro h j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    rw [getD_ofFn]
    exact h i (List.mem_filter.1 hi).2

theorem posL_ne (n : ℕ) (q : Fin n → Bool) (i : Fin n) (hi : q i = true) : posL n q ≠ [] := by
  intro h
  have h1 : i.val ∈ posL n q :=
    List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, hi⟩, rfl⟩
  rw [h] at h1
  exact absurd h1 (List.not_mem_nil)

/-! A monotone function on t bits as an or of ands over its minimal true sets -/

theorem dnf_circuit (t : ℕ) (g : (Fin t → Bool) → Bool)
    (hg : ∀ y y' : Fin t → Bool, (∀ j : Fin t, y j = true → y' j = true) →
      g y = true → g y' = true) :
    ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ t * t.choose (t / 2) + 1 ∧
      ∀ y : Fin t → Bool, M.eval (List.ofFn y) = g y := by
  classical
  by_cases h0 : g (fun _ => false) = true
  · refine ⟨⟨[⟨GateOp.and, []⟩], t⟩, ?_, ?_, ?_⟩
    · intro g' hg'
      rw [List.mem_singleton.1 hg']
      exact good_and _ (Nat.zero_le _)
    · show 1 ≤ t * t.choose (t / 2) + 1
      omega
    · intro y
      have h1 := V_new (List.ofFn y) [] ⟨GateOp.and, []⟩
      rw [List.length_ofFn] at h1
      have h2 : g y = true := hg _ y (fun j hj => absurd hj Bool.false_ne_true) h0
      rw [h2]
      exact h1
  · obtain ⟨A, hA⟩ : ∃ A : Finset (Finset (Fin t)), ∀ S : Finset (Fin t), S ∈ A ↔
        (g (fun j => decide (j ∈ S)) = true ∧
          ∀ S' : Finset (Fin t), S' ⊂ S → g (fun j => decide (j ∈ S')) = false) :=
      ⟨Finset.univ.filter (fun S : Finset (Fin t) => g (fun j => decide (j ∈ S)) = true ∧
          ∀ S' : Finset (Fin t), S' ⊂ S → g (fun j => decide (j ∈ S')) = false),
        fun S => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
    have hanti : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin t))) := by
      intro S hS S' hS' hne hsub
      have h1 := ((hA S).1 (Finset.mem_coe.1 hS)).1
      have h2 := ((hA S').1 (Finset.mem_coe.1 hS')).2 S
        (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
      rw [h1] at h2
      exact Bool.noConfusion h2
    have hcard : A.card ≤ t.choose (t / 2) := by
      have h := hanti.sperner
      rw [Fintype.card_fin] at h
      exact h
    have hchar : ∀ y : Fin t → Bool, g y = true ↔ ∃ S ∈ A, ∀ j ∈ S, y j = true := by
      intro y
      constructor
      · intro hy
        have hS0 : g (fun j => decide (j ∈ Finset.univ.filter (fun j : Fin t => y j = true)))
            = true := by
          have h1 : (fun j => decide (j ∈ Finset.univ.filter (fun j : Fin t => y j = true)))
              = y := by
            funext j
            simp
          rw [h1]
          exact hy
        obtain ⟨b, hb, hmin⟩ := exists_minimal_le_of_wellFoundedLT
          (fun S : Finset (Fin t) => g (fun j => decide (j ∈ S)) = true)
          (Finset.univ.filter (fun j : Fin t => y j = true)) hS0
        refine ⟨b, (hA b).2 ⟨hmin.1, ?_⟩, ?_⟩
        · intro S' hss
          cases hv : g (fun j => decide (j ∈ S')) with
          | false => rfl
          | true => exact absurd (hmin.2 hv hss.1) hss.2
        · intro j hj
          exact (Finset.mem_filter.1 (hb hj)).2
      · rintro ⟨S, hS, hy⟩
        exact hg _ y (fun j hj => hy j (of_decide_eq_true hj)) ((hA S).1 hS).1
    have hne : ∀ S ∈ A, ∃ j : Fin t, j ∈ S := by
      intro S hS
      by_contra hc
      have h1 : (fun j : Fin t => decide (j ∈ S)) = fun _ => false := by
        funext j
        exact decide_eq_false (fun hj => hc ⟨j, hj⟩)
      have h2 := ((hA S).1 hS).1
      rw [h1] at h2
      exact h0 h2
    have hOK : ∀ T ∈ A.toList.map (fun S => posL t (fun j => decide (j ∈ S))),
        TermOK t T := by
      intro T hT
      obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hT
      obtain ⟨j, hj⟩ := hne S (Finset.mem_toList.1 hS)
      exact ⟨posL_ne t _ j (decide_eq_true hj), posL_lt t _, posL_len t _⟩
    obtain ⟨hE, hS⟩ := allBuild_spec t (A.toList.map (fun S => posL t (fun j => decide (j ∈ S))))
      hOK [⟨GateOp.or, []⟩] t (by show t < t + 1; omega)
    refine ⟨⟨(allBuild t (A.toList.map (fun S => posL t (fun j => decide (j ∈ S))))
        [⟨GateOp.or, []⟩] t).1,
      (allBuild t (A.toList.map (fun S => posL t (fun j => decide (j ∈ S))))
        [⟨GateOp.or, []⟩] t).2⟩, ?_, ?_, ?_⟩
    · intro g' hg'
      refine hE.good ?_ g' hg'
      intro g2 hg2
      rw [List.mem_singleton.1 hg2]
      exact good_or _ (Nat.zero_le _)
    · have h1 := hE.len.2
      rw [List.length_map, Finset.length_toList] at h1
      have h2 : A.card * t ≤ t * t.choose (t / 2) := by
        rw [Nat.mul_comm t]
        exact Nat.mul_le_mul_right t hcard
      have h4 : ([(⟨GateOp.or, []⟩ : Gate)]).length = 1 := rfl
      show (allBuild t (A.toList.map (fun S => posL t (fun j => decide (j ∈ S))))
        [⟨GateOp.or, []⟩] t).1.length ≤ _
      omega
    · intro y
      have hF : V (List.ofFn y) [⟨GateOp.or, []⟩] t = false := by
        have h1 := V_new (List.ofFn y) [] ⟨GateOp.or, []⟩
        rw [List.length_ofFn] at h1
        exact h1
      show V (List.ofFn y) (allBuild t (A.toList.map (fun S => posL t (fun j => decide (j ∈ S))))
          [⟨GateOp.or, []⟩] t).1
        (allBuild t (A.toList.map (fun S => posL t (fun j => decide (j ∈ S))))
          [⟨GateOp.or, []⟩] t).2 = g y
      rw [hS (List.ofFn y) List.length_ofFn, hF, Bool.false_or, Bool.eq_iff_iff,
        List.any_eq_true, hchar y]
      constructor
      · rintro ⟨T, hT, hTv⟩
        obtain ⟨S, hS', rfl⟩ := List.mem_map.1 hT
        exact ⟨S, Finset.mem_toList.1 hS',
          fun j hj => (posL_all t _ y).1 hTv j (decide_eq_true hj)⟩
      · rintro ⟨S, hS', hy⟩
        exact ⟨posL t (fun j => decide (j ∈ S)),
          List.mem_map.2 ⟨S, Finset.mem_toList.2 hS', rfl⟩,
          (posL_all t _ y).2 (fun i hi => hy i (of_decide_eq_true hi))⟩

/-! The weight argument: t is at most w -/

theorem weight_gap (n t e w : ℕ) (L : Fin n → Sum Bool (Fin t))
    (H2 : ∀ j : Fin t, ∃ i : Fin n, L i = Sum.inr j)
    (H3 : ∀ y : Fin t → Bool,
      e ≤ (Finset.univ.filter
        (fun i : Fin n => Sum.elim (fun b : Bool => b) y (L i) = true)).card ∧
      (Finset.univ.filter
        (fun i : Fin n => Sum.elim (fun b : Bool => b) y (L i) = true)).card ≤ e + w) :
    t ≤ w := by
  classical
  choose φ hφ using H2
  have hinj : Function.Injective φ := by
    intro a b hab
    have h1 := hφ a
    rw [hab, hφ b] at h1
    exact (Sum.inr.inj h1).symm
  have hdisj : Disjoint
      (Finset.univ.filter
        (fun i : Fin n => Sum.elim (fun b : Bool => b) (fun _ : Fin t => false) (L i) = true))
      (Finset.univ.image φ) := by
    rw [Finset.disjoint_left]
    intro i hi him
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 him
    have h2 := (Finset.mem_filter.1 hi).2
    rw [hφ j] at h2
    exact Bool.false_ne_true h2
  have hsub : (Finset.univ.filter
        (fun i : Fin n => Sum.elim (fun b : Bool => b) (fun _ : Fin t => false) (L i) = true))
      ∪ (Finset.univ.image φ)
      ⊆ Finset.univ.filter
        (fun i : Fin n => Sum.elim (fun b : Bool => b) (fun _ : Fin t => true) (L i) = true) := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.1 hi with h | h
    · have h2 := (Finset.mem_filter.1 h).2
      revert h2
      cases L i with
      | inl b => exact id
      | inr j => intro _; rfl
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h
      rw [hφ j]
      rfl
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin] at hc
  have h0 := (H3 (fun _ => false)).1
  have h1 := (H3 (fun _ => true)).2
  omega

end PEqualNP.Outside.L_clb_896

open PEqualNP.Outside.L_clb_896 in
theorem PEqualNP.Outside.L_clb_896 : ∀ (n t e w : ℕ) (f : (Fin n → Bool) → Bool) (L : Fin n → Sum Bool (Fin t)),
  (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) →
  (∀ j : Fin t, ∃ i : Fin n, L i = Sum.inr j) →
  (∀ y : Fin t → Bool,
    e ≤ (Finset.univ.filter (fun i : Fin n => Sum.elim (fun b : Bool => b) y (L i) = true)).card ∧
    (Finset.univ.filter (fun i : Fin n => Sum.elim (fun b : Bool => b) y (L i) = true)).card ≤ e + w) →
  t ≤ w ∧
  ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ t * t.choose (t / 2) + 1 ∧
    ∀ y : Fin t → Bool,
      M.eval (List.ofFn y) = f (fun i : Fin n => Sum.elim (fun b : Bool => b) y (L i)) := by
  intro n t e w f L H1 H2 H3
  refine ⟨weight_gap n t e w L H2 H3, ?_⟩
  apply dnf_circuit t (fun y => f (fun i : Fin n => Sum.elim (fun b : Bool => b) y (L i)))
  intro y y' hyy hy
  refine H1 _ _ ?_ hy
  intro i
  show Sum.elim (fun b : Bool => b) y (L i) = true → Sum.elim (fun b : Bool => b) y' (L i) = true
  cases L i with
  | inl b => exact id
  | inr j => exact hyy j
