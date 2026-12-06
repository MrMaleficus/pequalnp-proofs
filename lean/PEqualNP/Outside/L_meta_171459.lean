import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171459

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem step_len (w : List Bool) (g : Gate) : (step w g).length = w.length + 1 := by
  simp [step]

theorem step_keep (w : List Bool) (g : Gate) (i : ℕ) (hi : i < w.length) :
    (step w g).getD i false = w.getD i false := by
  simp [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem step_last (w : List Bool) (g : Gate) :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem step_or (w : List Bool) (s l : ℕ) :
    (step w ⟨GateOp.or, [s, l]⟩).getD w.length false = (w.getD s false || w.getD l false) := by
  rw [step_last]; simp [GateOp.eval]

def orChain : ℕ → ℕ → List ℕ → List Gate
  | _, _, [] => []
  | s, b, l :: L => ⟨GateOp.or, [s, l]⟩ :: orChain b (b + 1) L

def chainOut : ℕ → ℕ → List ℕ → ℕ
  | s, _, [] => s
  | _, b, _ :: L => chainOut b (b + 1) L

theorem orChain_length (L : List ℕ) : ∀ s b, (orChain s b L).length = L.length := by
  induction L with
  | nil => intro s b; rfl
  | cons l L ih => intro s b; simp [orChain, ih]

theorem orChain_ops (L : List ℕ) : ∀ s b, ∀ g ∈ orChain s b L, g.op = GateOp.or ∧ g.inputs.length = 2 := by
  induction L with
  | nil => intro s b g hg; simp [orChain] at hg
  | cons l L ih =>
    intro s b g hg
    rw [orChain] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨rfl, rfl⟩
    · exact ih b (b + 1) g hg

theorem orChain_spec (L : List ℕ) : ∀ (s b : ℕ) (w : List Bool), w.length = b → s < b → (∀ l ∈ L, l < b) →
    chainOut s b L < b + L.length ∧
    (((orChain s b L).foldl step w).getD (chainOut s b L) false = true ↔
      (w.getD s false = true ∨ ∃ l ∈ L, w.getD l false = true)) := by
  induction L with
  | nil =>
    intro s b w hw hs _
    simp only [orChain, chainOut, List.foldl_nil, List.length_nil]
    exact ⟨by omega, by simp⟩
  | cons l L ih =>
    intro s b w hw hs hL
    have hl : l < b := hL l List.mem_cons_self
    have hlen : (step w ⟨GateOp.or, [s, l]⟩).length = b + 1 := by rw [step_len, hw]
    have hL' : ∀ l' ∈ L, l' < b + 1 := fun l' h => by
      have := hL l' (List.mem_cons_of_mem _ h); omega
    obtain ⟨h1, h2⟩ := ih b (b + 1) (step w ⟨GateOp.or, [s, l]⟩) hlen (by omega) hL'
    have hnew : (step w ⟨GateOp.or, [s, l]⟩).getD b false = (w.getD s false || w.getD l false) := by
      rw [← hw]; exact step_or w s l
    have hkeep : ∀ i, i < b → (step w ⟨GateOp.or, [s, l]⟩).getD i false = w.getD i false :=
      fun i hi => step_keep _ _ _ (by omega)
    refine ⟨by simp only [chainOut, List.length_cons]; omega, ?_⟩
    simp only [orChain, chainOut, List.foldl_cons]
    rw [h2, hnew]
    constructor
    · rintro (h | ⟨l', hm, h⟩)
      · rcases Bool.or_eq_true_iff.1 h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨l, List.mem_cons_self, h⟩
      · rw [hkeep l' (hL l' (List.mem_cons_of_mem _ hm))] at h
        exact Or.inr ⟨l', List.mem_cons_of_mem _ hm, h⟩
    · rintro (h | ⟨l', hm, h⟩)
      · exact Or.inl (by rw [h]; rfl)
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact Or.inl (by rw [h]; simp)
        · refine Or.inr ⟨l', hm, ?_⟩
          rw [hkeep l' (hL l' (List.mem_cons_of_mem _ hm))]
          exact h

theorem tri_mono (a b : ℕ) (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem pos_lt (i j w : ℕ) (hij : i < j) (hj : j < w) :
    j * (j - 1) / 2 + i < w * (w - 1) / 2 := by
  have h1 := tri_mono (j + 1) w hj
  have h2 := Nat.triangle_succ j
  omega

theorem decode : ∀ (w p : ℕ), p < w * (w - 1) / 2 →
    ∃ i j, i < j ∧ j < w ∧ p = j * (j - 1) / 2 + i := by
  intro w
  induction w with
  | zero => intro p hp; simp at hp
  | succ w ih =>
    intro p hp
    rw [Nat.triangle_succ] at hp
    by_cases h : p < w * (w - 1) / 2
    · obtain ⟨i, j, h1, h2, h3⟩ := ih p h
      exact ⟨i, j, h1, by omega, h3⟩
    · exact ⟨p - w * (w - 1) / 2, w, by omega, by omega, by omega⟩

def cliqueD (N m : ℕ) : Circuit :=
  ⟨orChain 0 N (List.range' 1 (m - 1)), chainOut 0 N (List.range' 1 (m - 1))⟩

theorem cliqueD_mono (N m : ℕ) : Monotone2 (cliqueD N m) := by
  intro g hg
  obtain ⟨h1, h2⟩ := orChain_ops _ _ _ g hg
  exact ⟨by simp [h1], by omega⟩

theorem cliqueD_size (N m : ℕ) : (cliqueD N m).size = m - 1 := by
  simp [cliqueD, Circuit.size, orChain_length]

theorem cliqueD_eval (N m : ℕ) (hm : 1 ≤ m) (hmN : m ≤ N) (xs : List Bool) (hxs : xs.length = N) :
    (cliqueD N m).eval xs = true ↔ ∃ p, p < m ∧ xs.getD p false = true := by
  have heval : (cliqueD N m).eval xs =
      ((orChain 0 N (List.range' 1 (m - 1))).foldl step xs).getD
        (chainOut 0 N (List.range' 1 (m - 1))) false := rfl
  rw [heval]
  have hL : ∀ l ∈ List.range' 1 (m - 1), l < N := by
    intro l hl
    rw [List.mem_range'_1] at hl
    omega
  rw [(orChain_spec _ 0 N xs hxs (by omega) hL).2]
  constructor
  · rintro (h | ⟨l, hl, h⟩)
    · exact ⟨0, by omega, h⟩
    · rw [List.mem_range'_1] at hl
      exact ⟨l, by omega, h⟩
  · rintro ⟨p, hp, h⟩
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · exact Or.inl h
    · exact Or.inr ⟨p, by rw [List.mem_range'_1]; omega, h⟩

theorem two_small (q w k : ℕ) (hk : 2 ≤ k) (hw : w + k = q + 2) (K : Finset (Fin q))
    (hK : K.card = k) :
    ∃ i ∈ K, ∃ j ∈ K, (i : ℕ) < (j : ℕ) ∧ (j : ℕ) < w := by
  have h1 : (K.filter (fun v : Fin q => ¬ (v : ℕ) < w)).card ≤ q - w := by
    have h := Finset.card_le_card_of_injOn (s := K.filter (fun v : Fin q => ¬ (v : ℕ) < w))
      (t := Finset.range (q - w)) (fun v : Fin q => (v : ℕ) - w)
      (by
        intro v hv
        have h1 := (Finset.mem_filter.1 hv).2
        have h2 := v.isLt
        exact Finset.mem_range.2 (by show (v : ℕ) - w < q - w; omega))
      (by
        intro a ha b hb hab
        have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
        have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
        apply Fin.ext
        have hab' : (a : ℕ) - w = (b : ℕ) - w := hab
        omega)
    rwa [Finset.card_range] at h
  have h2 := Finset.card_filter_add_card_filter_not (s := K) (fun v : Fin q => (v : ℕ) < w)
  have h3 : 1 < (K.filter (fun v : Fin q => (v : ℕ) < w)).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h3
  rw [Finset.mem_filter] at ha hb
  rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with h | h
  · exact ⟨a, ha.1, b, hb.1, h, hb.2⟩
  · exact ⟨b, hb.1, a, ha.1, h, ha.2⟩

def idx (w v : ℕ) : ℕ := if v < w then 0 else v - w + 1

theorem idx_lt (q k w v : ℕ) (hk : 2 ≤ k) (hw : w = q - k + 2) (hv : v < q) :
    idx w v < k - 1 := by
  unfold idx
  split <;> omega

def col (q k c w : ℕ) (hk : 2 ≤ k) (hw : w = q - k + 2) (f : Fin (k - 1) → Fin c) :
    Fin q → Fin c :=
  fun v => f ⟨idx w (v : ℕ), idx_lt q k w (v : ℕ) hk hw v.isLt⟩

theorem col_eq (q k c w : ℕ) (hk : 2 ≤ k) (hw : w = q - k + 2) (f : Fin (k - 1) → Fin c)
    (v : Fin q) (t : Fin (k - 1)) (h : idx w (v : ℕ) = (t : ℕ)) :
    col q k c w hk hw f v = f t := by
  show f ⟨idx w (v : ℕ), _⟩ = f t
  exact congrArg f (Fin.ext h)

theorem col_small (q k c w : ℕ) (hk : 2 ≤ k) (hw : w = q - k + 2) (f : Fin (k - 1) → Fin c)
    (a b : Fin q) (ha : (a : ℕ) < w) (hb : (b : ℕ) < w) :
    col q k c w hk hw f a = col q k c w hk hw f b := by
  rw [col_eq q k c w hk hw f a ⟨0, by omega⟩ (by simp [idx, ha]),
    col_eq q k c w hk hw f b ⟨0, by omega⟩ (by simp [idx, hb])]

theorem col_inj (q k c w : ℕ) (hk : 2 ≤ k) (hkq : k ≤ q) (hw : w = q - k + 2)
    (f g : Fin (k - 1) → Fin c) (hfg : col q k c w hk hw f = col q k c w hk hw g) : f = g := by
  funext t
  have ht := t.isLt
  by_cases h0 : (t : ℕ) = 0
  · have h := congrFun hfg ⟨0, by omega⟩
    rw [col_eq q k c w hk hw f ⟨0, by omega⟩ t (by unfold idx; simp only; split <;> omega),
      col_eq q k c w hk hw g ⟨0, by omega⟩ t (by unfold idx; simp only; split <;> omega)] at h
    exact h
  · have h := congrFun hfg ⟨(t : ℕ) + w - 1, by omega⟩
    rw [col_eq q k c w hk hw f ⟨(t : ℕ) + w - 1, by omega⟩ t
        (by unfold idx; simp only; split <;> omega),
      col_eq q k c w hk hw g ⟨(t : ℕ) + w - 1, by omega⟩ t
        (by unfold idx; simp only; split <;> omega)] at h
    exact h

theorem main (q k c w : ℕ) (hk : 2 ≤ k) (hkq : k ≤ q) (hw : w = q - k + 2) :
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
    D.size ≤ w * (w - 1) / 2 ∧
    (∀ x : Fin (q * (q - 1) / 2) → Bool,
      (∃ K : Finset (Fin q), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
        (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
      D.eval (List.ofFn x) = true) ∧
    c ^ (k - 1) ≤ ((Finset.univ : Finset (Fin q → Fin c)).filter (fun χ =>
      ∀ x : Fin (q * (q - 1) / 2) → Bool,
        (∀ i j : Fin q, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = decide (χ i ≠ χ j)) →
        D.eval (List.ofFn x) = false)).card := by
  have hw2 : 2 ≤ w := by omega
  have hwq : w ≤ q := by omega
  have hm1 : 1 ≤ w * (w - 1) / 2 :=
    le_trans (by decide : 1 ≤ 2 * (2 - 1) / 2) (tri_mono 2 w hw2)
  have hmN : w * (w - 1) / 2 ≤ q * (q - 1) / 2 := tri_mono w q hwq
  have hev := fun (x : Fin (q * (q - 1) / 2) → Bool) =>
    cliqueD_eval (q * (q - 1) / 2) (w * (w - 1) / 2) hm1 hmN (List.ofFn x) List.length_ofFn
  refine ⟨cliqueD (q * (q - 1) / 2) (w * (w - 1) / 2), cliqueD_mono _ _, ?_, ?_, ?_⟩
  · rw [cliqueD_size]
    exact Nat.sub_le _ _
  · rintro x ⟨K, hK, hcl⟩
    rw [hev]
    obtain ⟨i, hi, j, hj, hij, hjw⟩ := two_small q w k hk (by omega) K hK
    exact ⟨_, pos_lt _ _ _ hij hjw, hcl i hi j hj hij⟩
  · have hcard : c ^ (k - 1) = (Finset.univ : Finset (Fin (k - 1) → Fin c)).card := by
      simp
    rw [hcard]
    apply Finset.card_le_card_of_injOn (col q k c w hk hw)
    · intro f _
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro x hx
      rw [← Bool.not_eq_true, hev]
      rintro ⟨p, hp, hpt⟩
      obtain ⟨i, j, hij, hjw, rfl⟩ := decode w p hp
      have hc : col q k c w hk hw f ⟨i, by omega⟩ = col q k c w hk hw f ⟨j, by omega⟩ :=
        col_small q k c w hk hw f ⟨i, by omega⟩ ⟨j, by omega⟩
          (by show i < w; omega) (by show j < w; omega)
      have h : (List.ofFn x).getD (j * (j - 1) / 2 + i) false =
          decide (col q k c w hk hw f ⟨i, by omega⟩ ≠ col q k c w hk hw f ⟨j, by omega⟩) :=
        hx ⟨i, by omega⟩ ⟨j, by omega⟩ hij
      rw [h] at hpt
      exact of_decide_eq_true hpt hc
    · intro f _ g _ hfg
      exact col_inj q k c w hk hkq hw f g hfg

end PEqualNP.Outside.L_meta_171459

open PEqualNP.Outside.L_meta_171459 in
theorem PEqualNP.Outside.L_meta_171459 : ∀ (q k c : ℕ), 2 ≤ k → k ≤ q → 1 ≤ c →
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
    D.size ≤ (q - k + 2) * (q - k + 1) / 2 ∧
    (∀ x : Fin (q * (q - 1) / 2) → Bool,
      (∃ K : Finset (Fin q), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
        (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
      D.eval (List.ofFn x) = true) ∧
    c ^ (k - 1) ≤ ((Finset.univ : Finset (Fin q → Fin c)).filter (fun χ =>
      ∀ x : Fin (q * (q - 1) / 2) → Bool,
        (∀ i j : Fin q, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = decide (χ i ≠ χ j)) →
        D.eval (List.ofFn x) = false)).card := by
  intro q k c hk hkq _
  have h := main q k c (q - k + 2) hk hkq rfl
  exact h
