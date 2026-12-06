import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_728

/-! Generic part: a graph on an abstract vertex type, written as a list of bits. -/

def bit {V : Type} (n : ℕ) (eqv : V ≃ Fin n) (A : V → V → Bool) (p : ℕ) : Bool :=
  if h : p / n < n ∧ p % n < n then
    decide (p / n < p % n) && A (eqv.symm ⟨p / n, h.1⟩) (eqv.symm ⟨p % n, h.2⟩)
  else false

def enc {V : Type} (n : ℕ) (eqv : V ≃ Fin n) (A : V → V → Bool) : List Bool :=
  (List.range (n * n)).map (bit n eqv A)

lemma enc_length {V : Type} (n : ℕ) (eqv : V ≃ Fin n) (A : V → V → Bool) :
    (enc n eqv A).length = n * n := by
  simp [enc]

lemma enc_getD {V : Type} (n : ℕ) (eqv : V ≃ Fin n) (A : V → V → Bool) (p : ℕ) :
    (enc n eqv A).getD p false = if p < n * n then bit n eqv A p else false := by
  unfold enc
  by_cases h : p < n * n
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

lemma bit_pair {V : Type} (n : ℕ) (eqv : V ≃ Fin n) (A : V → V → Bool) (u v : Fin n)
    (p : ℕ) (hu : p / n = u.val) (hv : p % n = v.val) :
    bit n eqv A p = (decide (u < v) && A (eqv.symm u) (eqv.symm v)) := by
  unfold bit
  have h : p / n < n ∧ p % n < n := ⟨by rw [hu]; exact u.isLt, by rw [hv]; exact v.isLt⟩
  rw [dif_pos h]
  have e1 : (⟨p / n, h.1⟩ : Fin n) = u := Fin.ext hu
  have e2 : (⟨p % n, h.2⟩ : Fin n) = v := Fin.ext hv
  rw [e1, e2, hu, hv]
  rfl

lemma enc_getD_pair {V : Type} (n : ℕ) (eqv : V ≃ Fin n) (A : V → V → Bool) (u v : Fin n) :
    (enc n eqv A).getD (u.val * n + v.val) false
      = (decide (u < v) && A (eqv.symm u) (eqv.symm v)) := by
  have hn : 0 < n := Fin.pos u
  have h1 : (u.val * n + v.val) / n = u.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
  have h2 : (u.val * n + v.val) % n = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  have h3 : u.val * n + v.val < n * n := by
    have hu := u.isLt
    have hv := v.isLt
    calc u.val * n + v.val < u.val * n + n := by omega
      _ = (u.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hu
  rw [enc_getD, if_pos h3]
  exact bit_pair n eqv A u v _ h1 h2

lemma enc_dep {V X Y : Type} (n : ℕ) (eqv : V ≃ Fin n) (A : X → Y → V → V → Bool)
    (H : ∀ v w : V, (∀ x x' y, A x y v w = A x' y v w) ∨ (∀ x y y', A x y v w = A x y' v w))
    (p : ℕ) :
    (∀ x x' y, (enc n eqv (A x y)).getD p false = (enc n eqv (A x' y)).getD p false) ∨
    (∀ x y y', (enc n eqv (A x y)).getD p false = (enc n eqv (A x y')).getD p false) := by
  simp only [enc_getD]
  by_cases hp : p < n * n
  · simp only [if_pos hp]
    unfold bit
    by_cases h : p / n < n ∧ p % n < n
    · simp only [dif_pos h]
      rcases H (eqv.symm ⟨p / n, h.1⟩) (eqv.symm ⟨p % n, h.2⟩) with h1 | h1
      · left
        intro x x' y
        rw [h1 x x' y]
      · right
        intro x y y'
        rw [h1 x y y']
    · simp only [dif_neg h]
      left
      intros
      trivial
  · simp only [if_neg hp]
    left
    intros
    trivial

lemma clique_iff {V : Type} (n : ℕ) (eqv : V ≃ Fin n) (A : V → V → Bool)
    (hs : ∀ v w, A v w = A w v) (k : ℕ) :
    (∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
        (enc n eqv A).getD (u.val * n + v.val) false = true) ↔
    (∃ T : Finset V, T.card = k ∧ ∀ v ∈ T, ∀ w ∈ T, v ≠ w → A v w = true) := by
  simp only [enc_getD_pair, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨S, hS, h⟩
    refine ⟨S.map eqv.symm.toEmbedding, by simp [hS], ?_⟩
    intro v hv w hw hvw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.1 hw
    have hne : u ≠ u' := fun e => hvw (by rw [e])
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact (h u hu u' hu' h1).2
    · have := (h u' hu' u hu h1).2
      simp only [Equiv.coe_toEmbedding]
      rw [hs]
      exact this
  · rintro ⟨T, hT, h⟩
    refine ⟨T.map eqv.toEmbedding, by simp [hT], ?_⟩
    intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 hv
    refine ⟨huv, ?_⟩
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    refine h a ha a' ha' ?_
    rintro rfl
    exact lt_irrefl _ huv

lemma rep_getD (n i : ℕ) : (List.replicate n false).getD i false = false := by
  rw [List.getD_eq_getElem?_getD]
  exact List.getElem?_getD_replicate_default_eq _ _ _

/-! Blocks and parities. -/

def cnt {c : ℕ} (α β : Fin c → Bool) : ℕ :=
  (Finset.univ.filter (fun s : Fin c => α s = true ∧ β s = true)).card

def ip {c : ℕ} (α β : Fin c → Bool) : Bool := decide (cnt α β % 2 = 1)

def blk {b c : ℕ} (x : Fin (b * c) → Bool) (t : ℕ) : Fin c → Bool :=
  fun s => if h : t < b then x (finProdFinEquiv (⟨t, h⟩, s)) else false

def par {b c : ℕ} (x y : Fin (b * c) → Bool) (t : ℕ) : Bool :=
  decide ((∑ i ∈ Finset.range (t + 1), cnt (blk x i) (blk y i)) % 2 = 1)

lemma par_zero {b c : ℕ} (x y : Fin (b * c) → Bool) :
    par x y 0 = ip (blk x 0) (blk y 0) := by
  simp [par, ip]

lemma par_succ {b c : ℕ} (x y : Fin (b * c) → Bool) (t : ℕ) :
    par x y (t + 1) = xor (par x y t) (ip (blk x (t + 1)) (blk y (t + 1))) := by
  unfold par ip
  rw [Finset.sum_range_succ]
  generalize (∑ i ∈ Finset.range (t + 1), cnt (blk x i) (blk y i)) = m
  generalize cnt (blk x (t + 1)) (blk y (t + 1)) = k
  rcases Nat.mod_two_eq_zero_or_one m with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one k with h2 | h2 <;>
    simp [Nat.add_mod, h1, h2]

lemma total {b c : ℕ} (x y : Fin (b * c) → Bool) :
    (Finset.univ.filter (fun i : Fin (b * c) => x i = true ∧ y i = true)).card
      = ∑ t ∈ Finset.range b, cnt (blk x t) (blk y t) := by
  rw [← Fin.sum_univ_eq_sum_range (fun t => cnt (blk x t) (blk y t)) b]
  rw [Finset.card_filter]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  unfold cnt
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp [blk]

/-! The graph. -/

abbrev V (b c : ℕ) : Type := Bool ⊕ (Fin b × Bool × (Fin c → Bool) × (Fin c → Bool))

def anch {b c : ℕ} (x y : Fin (b * c) → Bool) (s : Bool)
    (w : Fin b × Bool × (Fin c → Bool) × (Fin c → Bool)) : Bool :=
  if s then decide (w.2.2.2 = blk y w.1.val) && (decide (w.1.val + 1 ≠ b) || w.2.1)
  else decide (w.2.2.1 = blk x w.1.val) &&
    (decide (w.1.val ≠ 0) || (w.2.1 == ip w.2.2.1 w.2.2.2))

def bb {b c : ℕ} (w w' : Fin b × Bool × (Fin c → Bool) × (Fin c → Bool)) : Bool :=
  if w'.1.val = w.1.val + 1 then w'.2.1 == xor w.2.1 (ip w'.2.2.1 w'.2.2.2)
  else if w.1.val = w'.1.val + 1 then w.2.1 == xor w'.2.1 (ip w.2.2.1 w.2.2.2)
  else decide (w.1.val ≠ w'.1.val)

def Adj {b c : ℕ} (x y : Fin (b * c) → Bool) : V b c → V b c → Bool
  | .inl s, .inl s' => xor s s'
  | .inl s, .inr w => anch x y s w
  | .inr w, .inl s => anch x y s w
  | .inr w, .inr w' => bb w w'

def grp {b c : ℕ} : V b c → Bool ⊕ Fin b
  | .inl s => .inl s
  | .inr w => .inr w.1

def wit {b c : ℕ} (x y : Fin (b * c) → Bool) : Bool ⊕ Fin b → V b c
  | .inl s => .inl s
  | .inr t => .inr (t, par x y t.val, blk x t.val, blk y t.val)

lemma bb_symm {b c : ℕ} (w w' : Fin b × Bool × (Fin c → Bool) × (Fin c → Bool)) :
    bb w w' = bb w' w := by
  unfold bb
  split_ifs <;> first | rfl | omega | exact decide_eq_decide.2 ⟨Ne.symm, Ne.symm⟩

lemma Adj_symm {b c : ℕ} (x y : Fin (b * c) → Bool) (v w : V b c) :
    Adj x y v w = Adj x y w v := by
  rcases v with s | w1 <;> rcases w with s' | w2
  · exact Bool.xor_comm _ _
  · rfl
  · rfl
  · exact bb_symm _ _

lemma Adj_dep {b c : ℕ} (v w : V b c) :
    (∀ x x' y : Fin (b * c) → Bool, Adj x y v w = Adj x' y v w) ∨
    (∀ x y y' : Fin (b * c) → Bool, Adj x y v w = Adj x y' v w) := by
  rcases v with s | w1 <;> rcases w with s' | w2
  · left
    intros
    rfl
  · cases s
    · right
      intros
      simp [Adj, anch]
    · left
      intros
      simp [Adj, anch]
  · cases s'
    · right
      intros
      simp [Adj, anch]
    · left
      intros
      simp [Adj, anch]
  · left
    intros
    rfl

lemma Adj_grp {b c : ℕ} (x y : Fin (b * c) → Bool) (v w : V b c) (h : grp v = grp w) :
    Adj x y v w = false := by
  rcases v with s | w1 <;> rcases w with s' | w2
  · have e : s = s' := Sum.inl.inj h
    subst e
    simp [Adj]
  · exact absurd h (by simp [grp])
  · exact absurd h (by simp [grp])
  · have e : w1.1 = w2.1 := Sum.inr.inj h
    simp [Adj, bb, e]

lemma grp_wit {b c : ℕ} (x y : Fin (b * c) → Bool) (g : Bool ⊕ Fin b) :
    grp (wit x y g) = g := by
  cases g <;> rfl

lemma anch_wit {b c : ℕ} (x y : Fin (b * c) → Bool) (hb : 0 < b)
    (hlast : par x y (b - 1) = true) (s : Bool) (t : Fin b) :
    anch x y s (t, par x y t.val, blk x t.val, blk y t.val) = true := by
  cases s
  · by_cases h0 : t.val = 0
    · simp [anch, h0, par_zero]
    · simp [anch, h0]
  · by_cases h1 : t.val + 1 = b
    · have e : t.val = b - 1 := by omega
      simp [anch, e, hlast]
    · simp [anch, h1]

lemma odd_clique {b c : ℕ} (hb : 0 < b) (x y : Fin (b * c) → Bool)
    (h : Odd (∑ t ∈ Finset.range b, cnt (blk x t) (blk y t))) :
    ∃ T : Finset (V b c), T.card = b + 2 ∧
      ∀ v ∈ T, ∀ w ∈ T, v ≠ w → Adj x y v w = true := by
  have hinj : Function.Injective (wit x y) :=
    Function.LeftInverse.injective (grp_wit x y)
  have hlast : par x y (b - 1) = true := by
    unfold par
    rw [Nat.sub_add_cancel hb]
    simpa using Nat.odd_iff.1 h
  refine ⟨Finset.univ.map ⟨wit x y, hinj⟩, ?_, ?_⟩
  · simp [Fintype.card_sum]
    omega
  intro v hv w hw hne
  obtain ⟨g, -, rfl⟩ := Finset.mem_map.1 hv
  obtain ⟨g', -, rfl⟩ := Finset.mem_map.1 hw
  simp only [Function.Embedding.coeFn_mk] at hne ⊢
  rcases g with s | t <;> rcases g' with s' | t'
  · have : s ≠ s' := fun e => hne (by rw [e])
    revert this
    cases s <;> cases s' <;> simp [wit, Adj]
  · exact anch_wit x y hb hlast s t'
  · exact anch_wit x y hb hlast s' t
  · have htt : t ≠ t' := fun e => hne (by rw [e])
    have hv : t.val ≠ t'.val := fun e => htt (Fin.ext e)
    simp only [wit, Adj, bb]
    split_ifs with h1 h2
    · rw [h1, par_succ]
      simp
    · rw [h2, par_succ]
      simp
    · simpa using hv

lemma clique_odd {b c : ℕ} (hb : 0 < b) (x y : Fin (b * c) → Bool)
    (T : Finset (V b c)) (hT : T.card = b + 2)
    (hadj : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → Adj x y v w = true) :
    Odd (∑ t ∈ Finset.range b, cnt (blk x t) (blk y t)) := by
  have hinj : Set.InjOn (grp (b := b) (c := c)) (T : Set (V b c)) := by
    intro v hv w hw h
    by_contra hne
    have h2 := hadj v hv w hw hne
    rw [Adj_grp x y v w h] at h2
    exact Bool.false_ne_true h2
  have himg : T.image grp = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hT]
    simp [Fintype.card_sum]
    omega
  have hsurj : ∀ g, ∃ v ∈ T, grp v = g := by
    intro g
    have hg : g ∈ T.image grp := by
      rw [himg]
      exact Finset.mem_univ _
    exact Finset.mem_image.1 hg
  have hanc : ∀ s : Bool, (Sum.inl s : V b c) ∈ T := by
    intro s
    obtain ⟨v, hv, h⟩ := hsurj (Sum.inl s)
    rcases v with s' | w
    · have e : s' = s := Sum.inl.inj h
      rw [← e]
      exact hv
    · exact absurd h (by simp [grp])
  have hblk : ∀ t : Fin b, ∃ a α β, (Sum.inr (t, a, α, β) : V b c) ∈ T := by
    intro t
    obtain ⟨v, hv, h⟩ := hsurj (Sum.inr t)
    rcases v with s | ⟨t', a, α, β⟩
    · exact absurd h (by simp [grp])
    · have e : t' = t := Sum.inr.inj h
      rw [← e]
      exact ⟨a, α, β, hv⟩
  choose a α β hmem using hblk
  have hx : ∀ t : Fin b, α t = blk x t.val ∧ (t.val = 0 → a t = ip (α t) (β t)) := by
    intro t
    have h2 := hadj _ (hanc false) _ (hmem t) (by simp)
    simp only [Adj, anch] at h2
    have h3 : α t = blk x t.val ∧ (¬ t.val = 0 ∨ a t = ip (α t) (β t)) := by simpa using h2
    exact ⟨h3.1, fun h0 => h3.2.resolve_left (fun hn => hn h0)⟩
  have hy : ∀ t : Fin b, β t = blk y t.val ∧ (t.val + 1 = b → a t = true) := by
    intro t
    have h2 := hadj _ (hanc true) _ (hmem t) (by simp)
    simp only [Adj, anch] at h2
    have h3 : β t = blk y t.val ∧ (¬ t.val + 1 = b ∨ a t = true) := by simpa using h2
    exact ⟨h3.1, fun h0 => h3.2.resolve_left (fun hn => hn h0)⟩
  have hstep : ∀ t t' : Fin b, t'.val = t.val + 1 →
      a t' = xor (a t) (ip (α t') (β t')) := by
    intro t t' h
    have hne : (Sum.inr (t, a t, α t, β t) : V b c) ≠ Sum.inr (t', a t', α t', β t') := by
      intro e
      have e2 : t = t' := (Prod.mk.inj (Sum.inr.inj e)).1
      rw [e2] at h
      omega
    have h2 := hadj _ (hmem t) _ (hmem t') hne
    simp only [Adj, bb, if_pos h] at h2
    simpa using h2
  have hind : ∀ k (h : k < b), a ⟨k, h⟩ = par x y k := by
    intro k
    induction k with
    | zero =>
      intro h
      rw [par_zero, (hx ⟨0, h⟩).2 rfl, (hx ⟨0, h⟩).1, (hy ⟨0, h⟩).1]
    | succ k ih =>
      intro h
      rw [hstep ⟨k, by omega⟩ ⟨k + 1, h⟩ rfl, ih (by omega), par_succ,
        (hx ⟨k + 1, h⟩).1, (hy ⟨k + 1, h⟩).1]
  have hlast := (hy ⟨b - 1, by omega⟩).2 (Nat.sub_add_cancel hb)
  rw [hind (b - 1) (by omega)] at hlast
  unfold par at hlast
  rw [Nat.sub_add_cancel hb] at hlast
  exact Nat.odd_iff.2 (by simpa using hlast)

lemma card_V (b c : ℕ) : Fintype.card (V b c) = 2 + 2 * b * 4 ^ c := by
  have h4 : (4 : ℕ) ^ c = 2 ^ c * 2 ^ c := by
    rw [← mul_pow]
    norm_num
  simp [V, Fintype.card_sum, Fintype.card_prod, h4]
  ring

end PEqualNP.Outside.L_clb_728

open PEqualNP.Outside.L_clb_728 in
theorem PEqualNP.Outside.L_clb_728 : ∀ b c : ℕ, ∃ e : (Fin (b * c) → Bool) → (Fin (b * c) → Bool) → List Bool,
  (∀ (x y : Fin (b * c) → Bool), (e x y).length = (2 + 2 * b * 4 ^ c) * (2 + 2 * b * 4 ^ c)) ∧
  (∀ p : ℕ, (∀ (x x' y : Fin (b * c) → Bool), (e x y).getD p false = (e x' y).getD p false) ∨
    (∀ (x y y' : Fin (b * c) → Bool), (e x y).getD p false = (e x y').getD p false)) ∧
  ∀ (x y : Fin (b * c) → Bool),
    ((∃ S : Finset (Fin (2 + 2 * b * 4 ^ c)), S.card = b + 2 ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
        (e x y).getD (u.val * (2 + 2 * b * 4 ^ c) + v.val) false = true) ↔
      Odd (Finset.univ.filter (fun i : Fin (b * c) => x i = true ∧ y i = true)).card) := by
  intro b c
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · refine ⟨fun _ _ => List.replicate ((2 + 2 * 0 * 4 ^ c) * (2 + 2 * 0 * 4 ^ c)) false,
      ?_, ?_, ?_⟩
    · intro x y
      simp
    · intro p
      left
      intros
      rfl
    · intro x y
      have hemp : IsEmpty (Fin (0 * c)) := by
        rw [Nat.zero_mul]
        infer_instance
      constructor
      · rintro ⟨S, hS, h⟩
        exfalso
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hS
        rcases lt_or_gt_of_ne huv with h1 | h1
        · have h2 := h u (by simp) v (by simp) h1
          exact Bool.false_ne_true ((rep_getD _ _).symm.trans h2)
        · have h2 := h v (by simp) u (by simp) h1
          exact Bool.false_ne_true ((rep_getD _ _).symm.trans h2)
      · intro h
        exfalso
        simp [Finset.univ_eq_empty] at h
  · obtain ⟨eqv⟩ : Nonempty (V b c ≃ Fin (2 + 2 * b * 4 ^ c)) :=
      ⟨Fintype.equivFinOfCardEq (card_V b c)⟩
    refine ⟨fun x y => enc (2 + 2 * b * 4 ^ c) eqv (Adj x y), ?_, ?_, ?_⟩
    · intro x y
      exact enc_length _ eqv _
    · exact enc_dep _ eqv Adj Adj_dep
    · intro x y
      rw [clique_iff _ eqv (Adj x y) (Adj_symm x y) (b + 2), total x y]
      exact ⟨fun ⟨T, hT, h⟩ => clique_odd hb x y T hT h, odd_clique hb x y⟩
