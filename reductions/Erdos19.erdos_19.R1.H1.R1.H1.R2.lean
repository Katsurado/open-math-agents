import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1
import Mathlib

/-!
# Colouring triples and pairs on thirteen points

For at most 32 blocks and at most one block of size four or five, count
the covered pairs and the blocks through each point. A four-point block
gives four independent odd-degree points in the pair graph. A five-point
block gives an even graph with at most eleven edges. The two graph
inputs group disjoint triples and assign allowed colours to the edges.
Written arguments appear in desk notes 755970, 755986, 758316, 761922,
763616 and 763661. Remaining orders and block shapes are kept in H1.

Credit: @Katsurado
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R2

open Finset
open scoped Classical

/-- The remaining orders, block sizes and block counts. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (n ≤ 12 ∨ (n = 13 ∧ (L.card ≤ 32 ∨ 55 ≤ L.card ∨
      ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 ∨
      (∃ b ∈ L, 7 ≤ b.card) ∨ 20 ≤ (L.filter fun b => 3 ≤ b.card).card))) →
    (n ≤ 12 ∨ 33 ≤ L.card ∨ (∃ b ∈ L, 6 ≤ b.card) ∨
      2 ≤ (L.filter (fun b => 4 ≤ b.card)).card) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- A matching of disjoint triples, assigning a separate colour to each unmatched triple. -/
def H2 : Prop := ∀ T : Finset (Finset (Fin 13)),
    (∀ b ∈ T, b.card = 3) →
    (∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1) →
    19 ≤ T.card → T.card ≤ 26 →
    ∃ c : Finset (Fin 13) → Fin 13,
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∧
      (∀ k, (T.filter (fun b => c b = k)).card ≤ 2) ∧
      (T.card ≤ 22 → ∀ a ∈ T, c a ≠ (12 : Fin 13))

/-- Edge-list extension for small graphs with zero or four independent odd-degree points. -/
def H3 : Prop := ∀ (P : Finset (Finset (Fin 13))) (F : Fin 13 → Finset (Fin 13)),
    let V := (Finset.univ : Finset (Fin 13)).filter (fun x => Odd ((P.filter (fun b => x ∈ b)).card))
    (∀ e ∈ P, e.card = 2) → (P.card ≤ 9 ∧ (V.card = 0 ∨ V.card = 4) ∨ P.card ≤ 11 ∧ V.card = 0) →
    (∀ e ∈ P, (e ∩ V).card ≤ 1) →
    (∀ x, (P.filter (fun b => x ∈ b)).card + 2 * (F x).card ≤ 12) →
    (∀ k l : Fin 13, k ≠ l →
      ((Finset.univ : Finset (Fin 13)).filter (fun x => k ∈ F x ∧ l ∈ F x)).card ≤ 4) →
    ∃ g : Finset (Fin 13) → Fin 13,
      (∀ e ∈ P, ∀ x ∈ e, g e ∉ F x) ∧
      ∀ a ∈ P, ∀ b ∈ P, a ≠ b → (a ∩ b).Nonempty → g a ≠ g b

lemma pair_weight_sum (L : Finset (Finset (Fin 13)))
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b) :
    (∑ b ∈ L, b.card.choose 2) = 78 := by
  classical
  have hdisj : (L : Set (Finset (Fin 13))).PairwiseDisjoint
      (fun b => b.powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint (a.powersetCard 2) (b.powersetCard 2)
    rw [Finset.disjoint_left]
    intro p hpa hpb
    obtain ⟨hsa, hcard⟩ := Finset.mem_powersetCard.mp hpa
    have hsb := (Finset.mem_powersetCard.mp hpb).1
    have hle := Finset.card_le_card (Finset.subset_inter hsa hsb)
    have hcap := lin a ha b hb hab
    omega
  have hunion : L.biUnion (fun b => b.powersetCard 2) =
      (Finset.univ : Finset (Fin 13)).powersetCard 2 := by
    ext p
    constructor
    · intro hp
      obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hb).2⟩
    · intro hp
      have hcard := (Finset.mem_powersetCard.mp hp).2
      obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp hcard
      obtain ⟨b, hb, hx, hy⟩ := cover x y hxy
      refine Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_powersetCard.mpr ⟨?_, hcard⟩⟩
      rw [heq]
      exact Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  calc
    _ = (L.biUnion (fun b => b.powersetCard 2)).card := by
      simp only [Finset.card_biUnion hdisj, Finset.card_powersetCard]
    _ = ((Finset.univ : Finset (Fin 13)).powersetCard 2).card := congrArg Finset.card hunion
    _ = 78 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] <;> decide

lemma pair_total (L : Finset (Finset (Fin 13)))
    (sizes : ∀ a ∈ L, 2 ≤ a.card ∧ a.card ≤ 4)
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b) :
    (L.filter (fun b => b.card = 2)).card +
      3 * (L.filter (fun b => b.card = 3)).card +
      6 * (L.filter (fun b => b.card = 4)).card = 78 := by
  classical
  let weight (k : ℕ) (b : Finset (Fin 13)) : ℕ := if b.card = k then 1 else 0
  have hcount (k : ℕ) : (∑ b ∈ L, weight k b) = (L.filter (fun b => b.card = k)).card := by
    simp [weight, Finset.sum_boole]
  calc
    _ = ∑ b ∈ L, (weight 2 b + 3 * weight 3 b + 6 * weight 4 b) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcount]
    _ = ∑ b ∈ L, b.card.choose 2 := by
      refine Finset.sum_congr rfl fun b hb => ?_
      obtain ⟨hlo, hhi⟩ := sizes b hb
      have cases' : b.card = 2 ∨ b.card = 3 ∨ b.card = 4 := by omega
      rcases cases' with h | h | h <;> simp [weight, h] <;> decide
    _ = 78 := pair_weight_sum L lin cover

lemma pair_total_five (L : Finset (Finset (Fin 13)))
    (sizes : ∀ a ∈ L, a.card = 2 ∨ a.card = 3 ∨ a.card = 5)
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b) :
    (L.filter (fun b => b.card = 2)).card +
      3 * (L.filter (fun b => b.card = 3)).card +
      10 * (L.filter (fun b => b.card = 5)).card = 78 := by
  classical
  let weight (k : ℕ) (b : Finset (Fin 13)) : ℕ := if b.card = k then 1 else 0
  have hcount (k : ℕ) : (∑ b ∈ L, weight k b) = (L.filter (fun b => b.card = k)).card := by
    simp [weight, Finset.sum_boole]
  calc
    _ = ∑ b ∈ L, (weight 2 b + 3 * weight 3 b + 10 * weight 5 b) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcount]
    _ = ∑ b ∈ L, b.card.choose 2 := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rcases sizes b hb with h | h | h <;> simp [weight, h] <;> decide
    _ = 78 := pair_weight_sum L lin cover

lemma point_weight_sum (L : Finset (Finset (Fin 13)))
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b)
    (x : Fin 13) :
    (∑ b ∈ L.filter (fun a => x ∈ a), (b.erase x).card) = 12 := by
  classical
  let S := L.filter (fun b => x ∈ b)
  have hdisj : (S : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase x) := by
    intro a ha b hb hab
    change Disjoint (a.erase x) (b.erase x)
    rw [Finset.disjoint_left]
    intro y hya hyb
    have hcap := lin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
    exact (Finset.mem_erase.mp hya).1 (Finset.card_le_one.mp hcap y
      (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hya).2, (Finset.mem_erase.mp hyb).2⟩)
      x (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩))
  have hunion : S.biUnion (fun b => b.erase x) = (Finset.univ : Finset (Fin 13)).erase x := by
    ext y
    constructor
    · intro hy
      obtain ⟨b, _, hyb⟩ := Finset.mem_biUnion.mp hy
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyb).1, Finset.mem_univ y⟩
    · intro hy
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      obtain ⟨b, hb, hxb, hyb⟩ := cover x y hyx.symm
      exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hxb⟩,
        Finset.mem_erase.mpr ⟨hyx, hyb⟩⟩
  calc
    _ = (S.biUnion (fun b => b.erase x)).card := (Finset.card_biUnion hdisj).symm
    _ = 12 := by rw [hunion]; simp

lemma point_tally (L : Finset (Finset (Fin 13)))
    (sizes : ∀ a ∈ L, 2 ≤ a.card ∧ a.card ≤ 4)
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b)
    (x : Fin 13) :
    ((L.filter (fun b => b.card = 2)).filter (fun b => x ∈ b)).card +
      2 * ((L.filter (fun b => b.card = 3)).filter (fun b => x ∈ b)).card +
      3 * ((L.filter (fun b => b.card = 4)).filter (fun b => x ∈ b)).card = 12 := by
  classical
  let S := L.filter (fun b => x ∈ b)
  let f (n : ℕ) (b : Finset (Fin 13)) := if b.card = n then (1 : ℕ) else 0
  have hcount (n : ℕ) :
      ((L.filter (fun b => b.card = n)).filter (fun b => x ∈ b)).card =
        ∑ b ∈ S, f n b := by
    have hswap : (L.filter (fun b => b.card = n)).filter (fun b => x ∈ b) =
        S.filter (fun b => b.card = n) := by
      ext b
      simp [S, and_assoc, and_left_comm, and_comm]
    rw [hswap]
    exact Finset.card_filter _ _
  rw [hcount 2, hcount 3, hcount 4]
  calc
    _ = ∑ b ∈ S, (f 2 b + 2 * f 3 b + 3 * f 4 b) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ b ∈ S, (b.erase x).card := by
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨hbL, hxb⟩ := Finset.mem_filter.mp hb
      obtain ⟨hmin, hmax⟩ := sizes b hbL
      have hcases : b.card = 2 ∨ b.card = 3 ∨ b.card = 4 := by omega
      rw [Finset.card_erase_of_mem hxb]
      rcases hcases with h | h | h <;> simp [f, h]
    _ = 12 := point_weight_sum L lin cover x

lemma point_tally_five (L : Finset (Finset (Fin 13)))
    (sizes : ∀ a ∈ L, a.card = 2 ∨ a.card = 3 ∨ a.card = 5)
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b)
    (x : Fin 13) :
    ((L.filter (fun b => b.card = 2)).filter (fun b => x ∈ b)).card +
      2 * ((L.filter (fun b => b.card = 3)).filter (fun b => x ∈ b)).card +
      4 * ((L.filter (fun b => b.card = 5)).filter (fun b => x ∈ b)).card = 12 := by
  classical
  let S := L.filter (fun b => x ∈ b)
  let f (n : ℕ) (b : Finset (Fin 13)) := if b.card = n then (1 : ℕ) else 0
  have hcount (n : ℕ) :
      ((L.filter (fun b => b.card = n)).filter (fun b => x ∈ b)).card =
        ∑ b ∈ S, f n b := by
    have hswap : (L.filter (fun b => b.card = n)).filter (fun b => x ∈ b) =
        S.filter (fun b => b.card = n) := by
      ext b
      simp [S, and_assoc, and_left_comm, and_comm]
    rw [hswap]
    exact Finset.card_filter _ _
  rw [hcount 2, hcount 3, hcount 5]
  calc
    _ = ∑ b ∈ S, (f 2 b + 2 * f 3 b + 4 * f 5 b) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ b ∈ S, (b.erase x).card := by
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨hbL, hxb⟩ := Finset.mem_filter.mp hb
      rw [Finset.card_erase_of_mem hxb]
      rcases sizes b hbL with h | h | h <;> simp [f, h]
    _ = 12 := point_weight_sum L lin cover x

lemma point_budget (L : Finset (Finset (Fin 13)))
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b)
    (x : Fin 13) :
    ((L.filter (fun b => b.card = 2)).filter (fun b => x ∈ b)).card +
      2 * ((L.filter (fun b => 3 ≤ b.card)).filter (fun b => x ∈ b)).card ≤ 12 := by
  classical
  let S := L.filter (fun b => x ∈ b)
  have count (p : Finset (Fin 13) → Prop) [DecidablePred p] :
      ((L.filter p).filter (fun b => x ∈ b)).card = ∑ b ∈ S, (if p b then 1 else 0 : ℕ) := by
    have swap : (L.filter p).filter (fun b => x ∈ b) = S.filter p := by
      ext b
      simp [S, and_assoc, and_left_comm, and_comm]
    rw [swap]
    exact Finset.card_filter _ _
  rw [count (fun b => b.card = 2), count (fun b => 3 ≤ b.card)]
  calc
    _ = ∑ b ∈ S, ((if b.card = 2 then 1 else 0) + 2 * (if 3 ≤ b.card then 1 else 0) : ℕ) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ ∑ b ∈ S, (b.erase x).card := by
      apply Finset.sum_le_sum
      intro b hb
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hb).2]
      by_cases he : b.card = 2
      · simp [he]
      · by_cases ht : 3 ≤ b.card <;> simp [he, ht] <;> omega
    _ = 12 := point_weight_sum L lin cover x

lemma small_geometry : ∀ L : Finset (Finset (Fin 13)),
    (∀ a ∈ L, 2 ≤ a.card ∧ a.card ≤ 4) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b) →
    L.card ≤ 32 → (L.filter (fun b => b.card = 4)).card ≤ 1 →
    let P := L.filter (fun b => b.card = 2)
    let T := L.filter (fun b => b.card = 3)
    let V := (Finset.univ : Finset (Fin 13)).filter (fun x => Odd ((P.filter (fun b => x ∈ b)).card))
    P.card ≤ 9 ∧ (V.card = 0 ∨ V.card = 4) ∧ (∀ e ∈ P, (e ∩ V).card ≤ 1) ∧
      21 ≤ T.card ∧ T.card ≤ 26 ∧ ((L.filter (fun b => b.card = 4)).Nonempty → T.card ≤ 22) := by
  classical
  intro L sizes lin cover hL hq
  let P := L.filter (fun b => b.card = 2)
  let T := L.filter (fun b => b.card = 3)
  let Q := L.filter (fun b => b.card = 4)
  let V := (Finset.univ : Finset (Fin 13)).filter (fun x => Odd ((P.filter (fun b => x ∈ b)).card))
  change P.card ≤ 9 ∧ (V.card = 0 ∨ V.card = 4) ∧ (∀ e ∈ P, (e ∩ V).card ≤ 1) ∧
    21 ≤ T.card ∧ T.card ≤ 26 ∧ (Q.Nonempty → T.card ≤ 22)
  change Q.card ≤ 1 at hq
  have total : P.card + 3 * T.card + 6 * Q.card = 78 := pair_total L sizes lin cover
  have tally (x : Fin 13) : (P.filter (fun e => x ∈ e)).card +
      2 * (T.filter (fun e => x ∈ e)).card + 3 * (Q.filter (fun e => x ∈ e)).card = 12 :=
    point_tally L sizes lin cover x
  have count : P.card + T.card + Q.card = L.card := by
    calc
      _ = ∑ b ∈ L, ((if b.card = 2 then 1 else 0) + (if b.card = 3 then 1 else 0) +
          (if b.card = 4 then 1 else 0) : ℕ) := by
        simp [P, T, Q, Finset.sum_add_distrib, Finset.sum_boole]
      _ = ∑ _b ∈ L, (1 : ℕ) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        obtain ⟨hlo, hhi⟩ := sizes b hb
        have hc : b.card = 2 ∨ b.card = 3 ∨ b.card = 4 := by omega
        rcases hc with h | h | h <;> simp [h]
      _ = L.card := by simp
  have hp : P.card ≤ 9 := by by_cases h0 : Q.card = 0 <;> omega
  have htlo : 21 ≤ T.card := by omega
  have hthi : T.card ≤ 26 := by omega
  by_cases hn : Q.Nonempty
  · obtain ⟨b, hb⟩ := hn
    have hbL : b ∈ L ∧ b.card = 4 := Finset.mem_filter.mp hb
    have hQ : Q = {b} := by
      ext a
      rw [Finset.mem_singleton]
      exact ⟨fun ha => Finset.card_le_one.mp hq a ha b hb, fun h => h.symm ▸ hb⟩
    have hq1 : Q.card = 1 := by simp [hQ]
    have hV : V = b := by
      ext x
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hx).2
        by_contra hxb
        have h0 : (Q.filter (fun e => x ∈ e)).card = 0 := by simp [hQ, hxb]
        have hd := tally x
        rw [h0] at hd
        omega
      · intro hx
        have h1 : (Q.filter (fun e => x ∈ e)).card = 1 := by simp [hQ, hx]
        have hd := tally x
        rw [h1] at hd
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, 4 - (T.filter (fun e => x ∈ e)).card, ?_⟩
        omega
    have meet (e : Finset (Fin 13)) (he : e ∈ P) : (e ∩ b).card ≤ 1 := by
      have heL : e ∈ L ∧ e.card = 2 := Finset.mem_filter.mp he
      apply lin e heL.1 b hbL.1
      intro heq
      have hh := heL.2
      rw [heq, hbL.2] at hh
      omega
    have hsub : b ⊆ P.biUnion (fun e => e ∩ b) := by
      intro x hx
      have hxV : x ∈ V := by rwa [hV]
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hxV).2
      have hpos : 0 < (P.filter (fun e => x ∈ e)).card := by omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      obtain ⟨heP, hxe⟩ := Finset.mem_filter.mp he
      exact Finset.mem_biUnion.mpr ⟨e, heP, Finset.mem_inter.mpr ⟨hxe, hx⟩⟩
    have hfour : 4 ≤ P.card := calc
      4 = b.card := hbL.2.symm
      _ ≤ (P.biUnion (fun e => e ∩ b)).card := Finset.card_le_card hsub
      _ ≤ P.card * 1 := Finset.card_biUnion_le_card_mul P (fun e => e ∩ b) 1 meet
      _ = P.card := Nat.mul_one _
    rw [hV]
    exact ⟨hp, Or.inr hbL.2, meet, htlo, hthi, fun _ => by omega⟩
  · have hQ : Q = ∅ := by
      ext a
      constructor
      · intro ha
        exact (hn ⟨a, ha⟩).elim
      · simp
    have hV : V = ∅ := by
      ext x
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hx).2
        have hd := tally x
        rw [hQ] at hd
        simp at hd
        exact False.elim (by omega)
      · simp
    rw [hV]
    exact ⟨hp, Or.inl (by simp), by simp, htlo, hthi, fun h => (hn h).elim⟩

lemma five_geometry (L : Finset (Finset (Fin 13)))
    (sizes : ∀ a ∈ L, a.card = 2 ∨ a.card = 3 ∨ a.card = 5)
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b)
    (small : L.card ≤ 32) (one : (L.filter (fun b => b.card = 5)).card = 1) :
    let P := L.filter (fun b => b.card = 2)
    let T := L.filter (fun b => b.card = 3)
    let V := (Finset.univ : Finset (Fin 13)).filter (fun x => Odd ((P.filter (fun b => x ∈ b)).card))
    P.card ≤ 11 ∧ V.card = 0 ∧ 19 ≤ T.card ∧ T.card ≤ 22 := by
  classical
  let P := L.filter (fun b => b.card = 2)
  let T := L.filter (fun b => b.card = 3)
  let Q := L.filter (fun b => b.card = 5)
  let V := (Finset.univ : Finset (Fin 13)).filter (fun x => Odd ((P.filter (fun b => x ∈ b)).card))
  change P.card ≤ 11 ∧ V.card = 0 ∧ 19 ≤ T.card ∧ T.card ≤ 22
  change Q.card = 1 at one
  have total : P.card + 3 * T.card + 10 * Q.card = 78 := pair_total_five L sizes lin cover
  have count : P.card + T.card + Q.card = L.card := by
    calc
      _ = ∑ b ∈ L, ((if b.card = 2 then 1 else 0) + (if b.card = 3 then 1 else 0) +
          (if b.card = 5 then 1 else 0) : ℕ) := by
        simp [P, T, Q, Finset.sum_add_distrib, Finset.sum_boole]
      _ = ∑ _b ∈ L, (1 : ℕ) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rcases sizes b hb with h | h | h <;> simp [h]
      _ = L.card := by simp
  have hV : V = ∅ := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hx).2
      have hd : (P.filter (fun e => x ∈ e)).card +
          2 * (T.filter (fun e => x ∈ e)).card + 4 * (Q.filter (fun e => x ∈ e)).card = 12 :=
        point_tally_five L sizes lin cover x
      exact False.elim (by omega)
    · simp
  have ht : 19 ≤ T.card := by omega
  exact ⟨by omega, by simp [hV], ht, by omega⟩

lemma block_geometry (L : Finset (Finset (Fin 13)))
    (sizes : ∀ b ∈ L, 2 ≤ b.card ∧ b.card ≤ 5)
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b)
    (small : L.card ≤ 32) (one : (L.filter (fun b => 4 ≤ b.card)).card ≤ 1) :
    let P := L.filter (fun b => b.card = 2)
    let T := L.filter (fun b => b.card = 3)
    let Q := L.filter (fun b => 4 ≤ b.card)
    let V := (Finset.univ : Finset (Fin 13)).filter (fun x => Odd ((P.filter (fun b => x ∈ b)).card))
    ((P.card ≤ 9 ∧ (V.card = 0 ∨ V.card = 4)) ∨ (P.card ≤ 11 ∧ V.card = 0)) ∧
      (∀ e ∈ P, (e ∩ V).card ≤ 1) ∧ 19 ≤ T.card ∧ T.card ≤ 26 ∧
      (Q.Nonempty → T.card ≤ 22) := by
  classical
  let P := L.filter (fun b => b.card = 2)
  let T := L.filter (fun b => b.card = 3)
  let Q := L.filter (fun b => 4 ≤ b.card)
  let V := (Finset.univ : Finset (Fin 13)).filter (fun x => Odd ((P.filter (fun b => x ∈ b)).card))
  change ((P.card ≤ 9 ∧ (V.card = 0 ∨ V.card = 4)) ∨ (P.card ≤ 11 ∧ V.card = 0)) ∧
    (∀ e ∈ P, (e ∩ V).card ≤ 1) ∧ 19 ≤ T.card ∧ T.card ≤ 26 ∧ (Q.Nonempty → T.card ≤ 22)
  change Q.card ≤ 1 at one
  by_cases hex : ∃ b ∈ L, b.card = 5
  · obtain ⟨b, hb, hfive⟩ := hex
    have hbQ : b ∈ Q := Finset.mem_filter.mpr ⟨hb, by omega⟩
    have sizes5 (a : Finset (Fin 13)) (ha : a ∈ L) :
        a.card = 2 ∨ a.card = 3 ∨ a.card = 5 := by
      by_cases hlarge : 4 ≤ a.card
      · have haQ : a ∈ Q := Finset.mem_filter.mpr ⟨ha, hlarge⟩
        have heq := Finset.card_le_one.mp one a haQ b hbQ
        exact Or.inr (Or.inr (by rw [heq, hfive]))
      · have hlo := (sizes a ha).1
        omega
    have hsingle : L.filter (fun a => a.card = 5) = {b} := by
      ext a
      rw [Finset.mem_singleton]
      constructor
      · intro ha
        obtain ⟨haL, ha5⟩ := Finset.mem_filter.mp ha
        have haQ : a ∈ Q := Finset.mem_filter.mpr ⟨haL, by omega⟩
        exact Finset.card_le_one.mp one a haQ b hbQ
      · rintro rfl
        exact Finset.mem_filter.mpr ⟨hb, hfive⟩
    have one5 : (L.filter (fun a => a.card = 5)).card = 1 := by simp [hsingle]
    obtain ⟨hp, hv, htlo, hthi⟩ := five_geometry L sizes5 lin cover small one5
    change P.card ≤ 11 at hp
    change V.card = 0 at hv
    change 19 ≤ T.card at htlo
    change T.card ≤ 22 at hthi
    have hVempty : V = ∅ := Finset.card_eq_zero.mp hv
    exact ⟨Or.inr ⟨hp, hv⟩, by simp [hVempty], htlo, by omega, fun _ => hthi⟩
  · have sizes4 (a : Finset (Fin 13)) (ha : a ∈ L) : 2 ≤ a.card ∧ a.card ≤ 4 := by
      obtain ⟨hlo, hhi⟩ := sizes a ha
      have hne : a.card ≠ 5 := fun h => hex ⟨a, ha, h⟩
      exact ⟨hlo, by omega⟩
    have hQ : Q = L.filter (fun a => a.card = 4) := by
      ext a
      simp only [Q, Finset.mem_filter]
      constructor
      · rintro ⟨ha, hlarge⟩
        have hle := (sizes4 a ha).2
        exact ⟨ha, by omega⟩
      · rintro ⟨ha, hfour⟩
        exact ⟨ha, by omega⟩
    have one4 : (L.filter (fun a => a.card = 4)).card ≤ 1 := hQ ▸ one
    obtain ⟨hp, hv, hmeet, htlo, hthi, hbound⟩ := small_geometry L sizes4 lin cover small one4
    change 21 ≤ T.card at htlo
    exact ⟨Or.inl ⟨hp, hv⟩, hmeet, by omega, hthi, fun h => hbound (hQ ▸ h)⟩

lemma color_large_parts (O T Q : Finset (Finset (Fin 13))) (hU : O = T ∪ Q)
    (hdis : Disjoint T Q) (hq : Q.card ≤ 1) (c : Finset (Fin 13) → Fin 13)
    (hproper : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b)
    (hcap : ∀ k, (T.filter (fun b => c b = k)).card ≤ 2)
    (hreserve : Q.Nonempty → ∀ a ∈ T, c a ≠ (12 : Fin 13)) :
    ∃ f : Finset (Fin 13) → Fin 13,
      (∀ a ∈ O, ∀ b ∈ O, a ≠ b → (a ∩ b).Nonempty → f a ≠ f b) ∧
      ∀ k, (O.filter (fun b => f b = k)).card ≤ 2 := by
  classical
  subst O
  by_cases hQ : Q.Nonempty
  · let f : Finset (Fin 13) → Fin 13 := fun a => if a ∈ T then c a else 12
    have outside {a : Finset (Fin 13)} (ha : a ∈ Q) : a ∉ T :=
      fun ht => Finset.disjoint_left.mp hdis ht ha
    refine ⟨f, ?_, ?_⟩
    · intro a ha b hb hab hi
      rcases Finset.mem_union.mp ha with hat | haq <;>
        rcases Finset.mem_union.mp hb with hbt | hbq
      · simpa only [f, if_pos hat, if_pos hbt] using hproper a hat b hbt hab hi
      · simpa only [f, if_pos hat, if_neg (outside hbq)] using hreserve hQ a hat
      · simpa only [f, if_neg (outside haq), if_pos hbt] using (hreserve hQ b hbt).symm
      · exact (hab (Finset.card_le_one.mp hq a haq b hbq)).elim
    · intro k
      by_cases hk : k = (12 : Fin 13)
      · subst k
        have hsub : (T ∪ Q).filter (fun b => f b = 12) ⊆ Q := by
          intro b hb
          obtain ⟨hbU, hcol⟩ := Finset.mem_filter.mp hb
          rcases Finset.mem_union.mp hbU with ht | hmem
          · have heq : c b = 12 := by simpa only [f, if_pos ht] using hcol
            exact (hreserve hQ b ht heq).elim
          · exact hmem
        exact (Finset.card_le_card hsub).trans (hq.trans (by decide))
      · have hsub : (T ∪ Q).filter (fun b => f b = k) ⊆ T.filter (fun b => c b = k) := by
          intro b hb
          obtain ⟨hbU, hcol⟩ := Finset.mem_filter.mp hb
          rcases Finset.mem_union.mp hbU with ht | hmem
          · exact Finset.mem_filter.mpr ⟨ht, by simpa only [f, if_pos ht] using hcol⟩
          · have heq : (12 : Fin 13) = k := by
              simpa only [f, if_neg (outside hmem)] using hcol
            exact (hk heq.symm).elim
        exact (Finset.card_le_card hsub).trans (hcap k)
  · have hE : Q = ∅ := by
      ext a
      constructor
      · intro ha
        exact (hQ ⟨a, ha⟩).elim
      · simp
    rw [hE, Finset.union_empty]
    exact ⟨c, hproper, hcap⟩

lemma overlap_budget (O : Finset (Finset (Fin 13))) (c : Finset (Fin 13) → Fin 13)
    (hlin : ∀ a ∈ O, ∀ b ∈ O, a ≠ b → (a ∩ b).card ≤ 1)
    (fiber : ∀ k, (O.filter (fun b => c b = k)).card ≤ 2)
    (k l : Fin 13) (hkl : k ≠ l) :
    ((Finset.univ : Finset (Fin 13)).filter (fun x =>
      k ∈ (O.filter (fun b => x ∈ b)).image c ∧
      l ∈ (O.filter (fun b => x ∈ b)).image c)).card ≤ 4 := by
  classical
  let K := O.filter (fun b => c b = k)
  let L := O.filter (fun b => c b = l)
  let cover (a : Finset (Fin 13)) := L.biUnion (fun b => a ∩ b)
  have cover_bound (a : Finset (Fin 13)) (ha : a ∈ K) : (cover a).card ≤ 2 := by
    have hak : a ∈ O ∧ c a = k := Finset.mem_filter.mp ha
    calc
      (cover a).card ≤ ∑ b ∈ L, (a ∩ b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ L, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro b hb
        have hbl : b ∈ O ∧ c b = l := Finset.mem_filter.mp hb
        apply hlin a hak.1 b hbl.1
        intro hab
        exact hkl (hak.2.symm.trans ((congrArg c hab).trans hbl.2))
      _ = L.card := by simp
      _ ≤ 2 := fiber l
  calc
    _ ≤ (K.biUnion cover).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxk, hxl⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨a, ha, hca⟩ := Finset.mem_image.mp hxk
      obtain ⟨b, hb, hcb⟩ := Finset.mem_image.mp hxl
      obtain ⟨haO, hxa⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbO, hxb⟩ := Finset.mem_filter.mp hb
      have haK : a ∈ K := Finset.mem_filter.mpr ⟨haO, hca⟩
      have hbL : b ∈ L := Finset.mem_filter.mpr ⟨hbO, hcb⟩
      exact Finset.mem_biUnion.mpr ⟨a, haK,
        Finset.mem_biUnion.mpr ⟨b, hbL, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩⟩
    _ ≤ K.card * 2 := Finset.card_biUnion_le_card_mul K cover 2 cover_bound
    _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 (fiber k)
    _ = 4 := rfl

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1.H1 := by
  classical
  intro residual matchTriples extendPairs n L hsize hlin hcover hcritical hrange
  by_cases rest : n ≤ 12 ∨ 33 ≤ L.card ∨ (∃ b ∈ L, 6 ≤ b.card) ∨
      2 ≤ (L.filter (fun b => 4 ≤ b.card)).card
  · exact residual n L hsize hlin hcover hcritical hrange rest
  have hn : n = 13 := by
    rcases hrange with small | ⟨hn, _⟩
    · exact (rest (Or.inl small)).elim
    · exact hn
  subst n
  have small : L.card ≤ 32 := by
    by_contra! h
    exact rest (Or.inr (Or.inl (by omega)))
  have sizes : ∀ b ∈ L, 2 ≤ b.card ∧ b.card ≤ 5 := by
    intro b hb
    refine ⟨hsize b hb, ?_⟩
    by_contra! h
    exact rest (Or.inr (Or.inr (Or.inl ⟨b, hb, by omega⟩)))
  let P := L.filter (fun b => b.card = 2)
  let T := L.filter (fun b => b.card = 3)
  let Q := L.filter (fun b => 4 ≤ b.card)
  let O := L.filter (fun b => 3 ≤ b.card)
  have hQ : Q.card ≤ 1 := by
    by_contra! h
    exact rest (Or.inr (Or.inr (Or.inr (by change 2 ≤ Q.card; omega))))
  obtain ⟨hP, hind, hTmin, hTmax, hQmax⟩ :=
    block_geometry L sizes hlin hcover small hQ
  have tmem {b} (hb : b ∈ T) : b ∈ L := (Finset.mem_filter.mp hb).1
  obtain ⟨c, hct, hcf, hcr⟩ := matchTriples T (fun _ hb => (Finset.mem_filter.mp hb).2)
    (fun a ha b hb => hlin a (tmem ha) b (tmem hb)) hTmin hTmax
  have parts : O = T ∪ Q := by
    ext b
    simp only [O, T, Q, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hb, hlarge⟩
      have bound := (sizes b hb).2
      rcases (show b.card = 3 ∨ 4 ≤ b.card by omega) with he | he
      · exact Or.inl ⟨hb,he⟩
      · exact Or.inr ⟨hb,he⟩
    · rintro (⟨hb,he⟩ | ⟨hb,he⟩) <;> exact ⟨hb, by omega⟩
  have sep : Disjoint T Q := by
    apply Finset.disjoint_left.mpr
    intro b ht hq
    have ht' : b.card = 3 := (Finset.mem_filter.mp ht).2
    have hq' : 4 ≤ b.card := (Finset.mem_filter.mp hq).2
    omega
  obtain ⟨f, hf, hcap⟩ := color_large_parts O T Q parts sep hQ c hct hcf
    (fun hne => hcr (hQmax hne))
  let F (x : Fin 13) := (O.filter (fun b => x ∈ b)).image f
  have bound (x : Fin 13) :
      (P.filter (fun b => x ∈ b)).card + 2*(F x).card ≤ 12 := by
    have hc : (F x).card ≤ (O.filter (fun b => x ∈ b)).card := Finset.card_image_le
    have hd : (P.filter (fun b => x ∈ b)).card + 2 * (O.filter (fun b => x ∈ b)).card ≤ 12 :=
      point_budget L hlin hcover x
    omega
  have hol {b} (hb : b ∈ O) : b ∈ L := (Finset.mem_filter.mp hb).1
  have overlap := overlap_budget O f (fun a ha b hb => hlin a (hol ha) b (hol hb)) hcap
  obtain ⟨g, avoid, hg⟩ := extendPairs P F (fun _ hb => (Finset.mem_filter.mp hb).2)
    hP hind bound overlap
  have old {b} (hb : b ∈ L) (h : b.card ≠ 2) : b ∈ O := by
    have lower := hsize b hb
    exact Finset.mem_filter.mpr ⟨hb, by omega⟩
  have forbidden {b x} (hb : b ∈ O) (hx : x ∈ b) : f b ∈ F x :=
    Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb,hx⟩, rfl⟩
  refine ⟨fun a => if a.val.card = 2 then g a.val else f a.val, ?_⟩
  intro A B hne hit
  have hAB : A.val ≠ B.val := fun he => hne (Subtype.ext he)
  by_cases ha : A.val.card = 2
  · by_cases hb : B.val.card = 2
    · simp only [if_pos ha, if_pos hb]
      exact hg A.val (Finset.mem_filter.mpr ⟨A.property,ha⟩) B.val
        (Finset.mem_filter.mpr ⟨B.property,hb⟩) hAB hit
    · simp only [if_pos ha, if_neg hb]
      obtain ⟨x,hx⟩ := hit
      obtain ⟨hxa,hxb⟩ := Finset.mem_inter.mp hx
      intro eq
      exact avoid A.val (Finset.mem_filter.mpr ⟨A.property,ha⟩) x hxa
        (eq.symm ▸ forbidden (old B.property hb) hxb)
  · by_cases hb : B.val.card = 2
    · simp only [if_neg ha, if_pos hb]
      obtain ⟨x,hx⟩ := hit
      obtain ⟨hxa,hxb⟩ := Finset.mem_inter.mp hx
      intro eq
      exact avoid B.val (Finset.mem_filter.mpr ⟨B.property,hb⟩) x hxb
        (eq ▸ forbidden (old A.property ha) hxa)
    · simp only [if_neg ha, if_neg hb]
      exact hf A.val (old A.property ha) B.val (old B.property hb) hAB hit

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R2
