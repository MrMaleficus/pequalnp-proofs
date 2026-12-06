import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_759

open PEqualNP.CircuitLowerBounds

def ren (r : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map r⟩

theorem sim {α : Type} (d : α) (F : GateOp → List α → α) (r : ℕ → ℕ) (a b : ℕ)
    (hr1 : ∀ w, w < a → r w < b) (hr2 : ∀ t, r (a + t) = b + t) (gs : List Gate) :
    ∀ (t : ℕ) (wC wP : List α), wC.length = a + t → wP.length = b + t →
      (∀ w, wP.getD (r w) d = wC.getD w d) →
      ∀ w, ((gs.map (ren r)).foldl
          (fun w g => w ++ [F g.op (g.inputs.map fun i => w.getD i d)]) wP).getD (r w) d
        = (gs.foldl (fun w g => w ++ [F g.op (g.inputs.map fun i => w.getD i d)]) wC).getD w d := by
  induction gs with
  | nil => intro t wC wP _ _ h w; exact h w
  | cons g gs ih =>
    intro t wC wP hC hP h
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    have hv : F (ren r g).op ((ren r g).inputs.map fun i => wP.getD i d)
        = F g.op (g.inputs.map fun i => wC.getD i d) := by
      simp only [ren, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact h i
    rw [hv]
    apply ih (t + 1)
    · rw [List.length_append, List.length_singleton]; omega
    · rw [List.length_append, List.length_singleton]; omega
    · intro w
      rcases Nat.lt_or_ge w (a + t) with h1 | h1
      · have h2 : r w < b + t := by
          rcases Nat.lt_or_ge w a with h3 | h3
          · have := hr1 w h3; omega
          · obtain ⟨s, rfl⟩ : ∃ s, w = a + s := ⟨w - a, by omega⟩
            rw [hr2]; omega
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
        exact h w
      · obtain ⟨s, rfl⟩ : ∃ s, w = a + s := ⟨w - a, by omega⟩
        rw [hr2]
        rcases Nat.eq_or_lt_of_le (show t ≤ s by omega) with h2 | h2
        · subst h2
          rw [← hP]
          conv_rhs => rw [← hC]
          simp [List.getD_eq_getElem?_getD]
        · rw [List.getD_eq_default _ _ (by rw [List.length_append, List.length_singleton]; omega),
            List.getD_eq_default _ _ (by rw [List.length_append, List.length_singleton]; omega)]

theorem tri_succ (j : ℕ) : (j + 1).choose 2 = j.choose 2 + j := by
  rw [Nat.choose_two_right, Nat.choose_two_right, Nat.triangle_succ]

theorem tri_inj (i j i' j' : ℕ) (hi : i < j) (hi' : i' < j')
    (h : j.choose 2 + i = j'.choose 2 + i') : i = i' := by
  rcases lt_trichotomy j j' with hj | hj | hj
  · have := Nat.choose_le_choose 2 (show j + 1 ≤ j' by omega)
    rw [tri_succ] at this; omega
  · subst hj; omega
  · have := Nat.choose_le_choose 2 (show j' + 1 ≤ j by omega)
    rw [tri_succ] at this; omega

theorem dec_exists : ∃ dec : ℕ → ℕ, ∀ i j, i < j → dec (j.choose 2 + i) = i := by
  classical
  refine ⟨fun e => if h : ∃ p : ℕ × ℕ, p.1 < p.2 ∧ p.2.choose 2 + p.1 = e
    then (Classical.choose h).1 else 0, ?_⟩
  intro i j hij
  have h : ∃ p : ℕ × ℕ, p.1 < p.2 ∧ p.2.choose 2 + p.1 = j.choose 2 + i := ⟨(i, j), hij, rfl⟩
  show (if h : ∃ p : ℕ × ℕ, p.1 < p.2 ∧ p.2.choose 2 + p.1 = j.choose 2 + i
    then (Classical.choose h).1 else 0) = i
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  exact tri_inj _ _ _ _ h1 hij h2

theorem tri_cover (n : ℕ) : ∀ e, e < n.choose 2 → ∃ i j, i < j ∧ j < n ∧ e = j.choose 2 + i := by
  induction n with
  | zero => intro e he; simp at he
  | succ n ih =>
    intro e he
    rw [tri_succ] at he
    rcases Nat.lt_or_ge e (n.choose 2) with h | h
    · obtain ⟨i, j, h1, h2, h3⟩ := ih e h
      exact ⟨i, j, h1, by omega, h3⟩
    · exact ⟨e - n.choose 2, n, by omega, by omega, by omega⟩

def rmap (dec : ℕ → ℕ) (M N w : ℕ) : ℕ :=
  if w < M then dec w else if w < 2 * M then N + dec (w - M) else 2 * N + (w - 2 * M)

theorem rmap_lt (dec : ℕ → ℕ) (M N : ℕ) (hd : ∀ e, e < M → dec e < N) (w : ℕ)
    (hw : w < 2 * M) : rmap dec M N w < 2 * N := by
  unfold rmap
  split_ifs with h1
  · have := hd w h1; omega
  · have := hd (w - M) (by omega); omega

theorem rmap_gate (dec : ℕ → ℕ) (M N t : ℕ) : rmap dec M N (2 * M + t) = 2 * N + t := by
  unfold rmap
  rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

theorem base_w (dec : ℕ → ℕ) (M N : ℕ) (hd : ∀ e, e < M → dec e < N) (y : List Bool)
    (hy : y.length = N) (w : ℕ) :
    (y ++ y.map (fun b => !b)).getD (rmap dec M N w) false =
      (((List.range M).map (fun e => y.getD (dec e) false)) ++
        ((List.range M).map (fun e => y.getD (dec e) false)).map (fun b => !b)).getD w false := by
  unfold rmap
  split_ifs with h1 h2
  · have := hd w h1
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega),
      List.getElem?_append_left (by rw [List.length_map, List.length_range]; exact h1)]
    simp [h1, List.getD_eq_getElem?_getD]
  · have := hd (w - M) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega),
      List.getElem?_append_right (by rw [List.length_map, List.length_range]; omega)]
    have h3 : w - M < M := by omega
    simp [hy, h3, this, List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem base_d (r : ℕ → ℕ) (a b w : ℕ) :
    (List.replicate b 0).getD (r w) 0 = (List.replicate a 0).getD w 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

theorem count_card (y : List Bool) :
    ((Finset.range y.length).filter (fun i => y.getD i false = true)).card = y.count true := by
  induction y using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert,
      List.count_append, ← ih]
    have hf : (Finset.range l.length).filter (fun i => (l ++ [a]).getD i false = true)
        = (Finset.range l.length).filter (fun i => l.getD i false = true) := by
      apply Finset.filter_congr
      intro i hi
      rw [Finset.mem_range] at hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    rw [hf]
    cases a
    · simp [List.getD_eq_getElem?_getD]
    · rw [if_pos (by simp [List.getD_eq_getElem?_getD]),
        Finset.card_insert_of_notMem (by simp)]
      simp

theorem clique_iff (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (y : List Bool) (hy : y.length = n - 1) :
    (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
      y.getD (i : ℕ) false = true) ↔ k - 1 ≤ y.count true := by
  rw [← count_card]
  constructor
  · rintro ⟨S, hS, hcl⟩
    have hne : S.Nonempty := by rw [← Finset.card_pos]; omega
    have hsub : (S.erase (S.max' hne)).image (fun v : Fin n => (v : ℕ)) ⊆
        (Finset.range y.length).filter (fun i => y.getD i false = true) := by
      intro a ha
      rw [Finset.mem_image] at ha
      obtain ⟨v, hv, rfl⟩ := ha
      rw [Finset.mem_erase] at hv
      have hlt : v < S.max' hne := lt_of_le_of_ne (Finset.le_max' S v hv.2) hv.1
      have hval := hcl v hv.2 _ (Finset.max'_mem S hne) hlt
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hval⟩
      by_contra hc
      rw [List.getD_eq_default _ _ (by omega)] at hval
      exact Bool.false_ne_true hval
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective,
      Finset.card_erase_of_mem (Finset.max'_mem S hne), hS] at hcard
    exact hcard
  · intro h
    obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq h
    have hUlt : ∀ a ∈ U, a < n - 1 := by
      intro a ha
      have := hU ha
      rw [Finset.mem_filter, Finset.mem_range] at this
      omega
    have hUv : ∀ a ∈ U, y.getD a false = true := by
      intro a ha
      have := hU ha
      rw [Finset.mem_filter] at this
      exact this.2
    refine ⟨Finset.univ.filter (fun v : Fin n => (v : ℕ) ∈ U ∨ (v : ℕ) = n - 1), ?_, ?_⟩
    · rw [← Finset.card_image_of_injective _ Fin.val_injective]
      have himg : (Finset.univ.filter (fun v : Fin n => (v : ℕ) ∈ U ∨ (v : ℕ) = n - 1)).image
          Fin.val = insert (n - 1) U := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert]
        constructor
        · rintro ⟨v, hv, rfl⟩
          tauto
        · intro ha
          have hlt : a < n := by
            rcases ha with ha | ha
            · omega
            · have := hUlt a ha; omega
          exact ⟨⟨a, hlt⟩, by tauto, rfl⟩
      rw [himg, Finset.card_insert_of_notMem, hUc]
      · omega
      · intro hc
        have := hUlt _ hc
        omega
    · intro i hi j hj hij
      rw [Finset.mem_filter] at hi
      rcases hi.2 with h1 | h1
      · exact hUv _ h1
      · have := j.isLt
        omega

theorem final : ∀ (n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 1 ≤ k → k ≤ n →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  ∃ P : PEqualNP.CircuitLowerBounds.Circuit,
    (∀ g ∈ P.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
    P.size ≤ C.size ∧
    P.depth (2 * (n - 1)) ≤ C.depth (2 * n.choose 2) ∧
    ∀ y : List Bool, y.length = n - 1 →
      (P.eval (y ++ y.map (fun b => !b)) = true ↔ k - 1 ≤ y.count true) := by
  intro n k C hk hkn hops hC
  obtain ⟨dec, hdec⟩ := dec_exists
  have hdlt : ∀ e, e < n.choose 2 → dec e < n - 1 := by
    intro e he
    obtain ⟨i, j, h1, h2, rfl⟩ := tri_cover n e he
    rw [hdec i j h1]; omega
  have hr1 := rmap_lt dec (n.choose 2) (n - 1) hdlt
  have hr2 := rmap_gate dec (n.choose 2) (n - 1)
  refine ⟨⟨C.gates.map (ren (rmap dec (n.choose 2) (n - 1))),
    rmap dec (n.choose 2) (n - 1) C.output⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact hops g' hg'
  · apply le_of_eq
    simp [Circuit.size]
  · apply le_of_eq
    unfold Circuit.depth Circuit.depths
    exact sim 0 (fun _ l => l.foldr max 0 + 1) (rmap dec (n.choose 2) (n - 1))
      (2 * n.choose 2) (2 * (n - 1)) hr1 hr2 C.gates 0 _ _ (by simp) (by simp)
      (base_d _ _ _) C.output
  · intro y hy
    have hxl : ((List.range (n.choose 2)).map (fun e => y.getD (dec e) false)).length
        = n.choose 2 := by simp
    have heq : (Circuit.mk (C.gates.map (ren (rmap dec (n.choose 2) (n - 1))))
        (rmap dec (n.choose 2) (n - 1) C.output)).eval (y ++ y.map (fun b => !b))
        = C.eval (((List.range (n.choose 2)).map (fun e => y.getD (dec e) false)) ++
          ((List.range (n.choose 2)).map (fun e => y.getD (dec e) false)).map (fun b => !b)) := by
      unfold Circuit.eval Circuit.wires
      exact sim false (fun op l => op.eval l) (rmap dec (n.choose 2) (n - 1))
        (2 * n.choose 2) (2 * (n - 1)) hr1 hr2 C.gates 0 _ _ (by simp; omega) (by simp; omega)
        (base_w dec (n.choose 2) (n - 1) hdlt y hy) C.output
    rw [heq, hC _ hxl, ← clique_iff n k hk hkn y hy]
    apply exists_congr
    intro S
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    apply forall_congr'
    intro _
    apply forall_congr'
    intro j
    apply forall_congr'
    intro _
    apply forall_congr'
    intro hij
    have hj := j.isLt
    have hm := Nat.choose_le_choose 2 (show (j : ℕ) + 1 ≤ n by omega)
    rw [tri_succ] at hm
    have hlt : (j : ℕ).choose 2 + (i : ℕ) < n.choose 2 := by omega
    rw [← Nat.choose_two_right, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hlt, Option.map_some, Option.getD_some, hdec _ _ hij]

end PEqualNP.Outside.L_clb_759

open PEqualNP.Outside.L_clb_759 in
theorem PEqualNP.Outside.L_clb_759 : ∀ (n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 1 ≤ k → k ≤ n →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  ∃ P : PEqualNP.CircuitLowerBounds.Circuit,
    (∀ g ∈ P.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
    P.size ≤ C.size ∧
    P.depth (2 * (n - 1)) ≤ C.depth (2 * n.choose 2) ∧
    ∀ y : List Bool, y.length = n - 1 →
      (P.eval (y ++ y.map (fun b => !b)) = true ↔ k - 1 ≤ y.count true) := by
  exact final
