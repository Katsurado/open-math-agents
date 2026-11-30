import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1
import Mathlib

/-!
# Colouring triples and pairs on thirteen points

For at most 32 blocks and at most one block of size four or five, count
the covered pairs and the blocks through each point. A four-point block
gives four independent odd-degree points in the pair graph. A five-point
block gives an even graph with at most eleven edges. Disjoint triples are paired by Tutte's theorem. An intersecting family
has at most seven members, and every subfamily of at least nineteen
triples has a connected disjointness graph. Colouring the remaining
two-point blocks and treating other orders and block shapes are the
two inputs. Written arguments for the edge colourings appear in desk
notes 755986, 758316, 761922, 763616 and 763661.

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

/-- Edge-list extension for small graphs with zero or four independent odd-degree points. -/
def H2 : Prop := ∀ (P : Finset (Finset (Fin 13))) (F : Fin 13 → Finset (Fin 13)),
    let V := (Finset.univ : Finset (Fin 13)).filter (fun x => Odd ((P.filter (fun b => x ∈ b)).card))
    (∀ e ∈ P, e.card = 2) → (P.card ≤ 9 ∧ (V.card = 0 ∨ V.card = 4) ∨ P.card ≤ 11 ∧ V.card = 0) →
    (∀ e ∈ P, (e ∩ V).card ≤ 1) →
    (∀ x, (P.filter (fun b => x ∈ b)).card + 2 * (F x).card ≤ 12) →
    (∀ k l : Fin 13, k ≠ l →
      ((Finset.univ : Finset (Fin 13)).filter (fun x => k ∈ F x ∧ l ∈ F x)).card ≤ 4) →
    ∃ g : Finset (Fin 13) → Fin 13,
      (∀ e ∈ P, ∀ x ∈ e, g e ∉ F x) ∧
      ∀ a ∈ P, ∀ b ∈ P, a ≠ b → (a ∩ b).Nonempty → g a ≠ g b

lemma pair_sets_disjoint (L : Finset (Finset (Fin 13)))
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    (L : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.powersetCard 2) := by
  classical
  intro a ha b hb hab
  change Disjoint (a.powersetCard 2) (b.powersetCard 2)
  rw [Finset.disjoint_left]
  intro p hpa hpb
  obtain ⟨hsa, hcard⟩ := Finset.mem_powersetCard.mp hpa
  have hsb := (Finset.mem_powersetCard.mp hpb).1
  have hle := Finset.card_le_card (Finset.subset_inter hsa hsb)
  have hcap := lin a ha b hb hab
  omega

lemma pair_weight_sum (L : Finset (Finset (Fin 13)))
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b) :
    (∑ b ∈ L, b.card.choose 2) = 78 := by
  classical
  have hdisj := pair_sets_disjoint L lin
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

lemma triple_count_bound (T : Finset (Finset (Fin 13))) (hsize : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1) : T.card ≤ 26 := by
  classical
  have sub : T.biUnion (fun a => a.powersetCard 2) ⊆
      (Finset.univ : Finset (Fin 13)).powersetCard 2 := by
    intro p hp
    obtain ⟨a, _, hpa⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hpa).2⟩
  have total : 3 * T.card ≤ 78 := calc
    _ = ∑ _a ∈ T, (3 : ℕ) := by simp [Nat.mul_comm]
    _ = ∑ a ∈ T, (a.powersetCard 2).card := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.card_powersetCard, hsize a ha] <;> decide
    _ = (T.biUnion (fun a => a.powersetCard 2)).card :=
      (Finset.card_biUnion (pair_sets_disjoint T hlin)).symm
    _ ≤ _ := Finset.card_le_card sub
    _ = 78 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] <;> decide
  omega

lemma triple_pencil (T : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    (x : Fin 13) : (T.filter (fun a => x ∈ a)).card ≤ 6 := by
  classical
  let S := T.filter (fun a => x ∈ a)
  have hdisj : (S : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase x) := by
    intro a ha b hb hab
    change Disjoint (a.erase x) (b.erase x)
    rw [Finset.disjoint_left]
    intro y hya hyb
    have hcap := hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
    exact (Finset.mem_erase.mp hya).1 (Finset.card_le_one.mp hcap y
      (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hya).2, (Finset.mem_erase.mp hyb).2⟩)
      x (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩))
  have htotal : S.card * 2 ≤ 12 := by
    calc
      S.card * 2 = ∑ _b ∈ S, (2 : ℕ) := by simp
      _ = ∑ b ∈ S, (b.erase x).card := by
        apply Finset.sum_congr rfl
        intro b hb
        obtain ⟨hbT, hxb⟩ := Finset.mem_filter.mp hb
        rw [Finset.card_erase_of_mem hxb, hsize b hbT]
      _ = (S.biUnion (fun b => b.erase x)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ ((Finset.univ : Finset (Fin 13)).erase x).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨b, _, hyb⟩ := Finset.mem_biUnion.mp hy
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyb).1, Finset.mem_univ y⟩
      _ = 12 := by simp
  change S.card ≤ 6
  omega

lemma triple_meets_bound (T : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    {a : Finset (Fin 13)} (ha : a ∈ T) :
    (T.filter (fun b => (b ∩ a).Nonempty)).card ≤ 16 := by
  classical
  let M := T.filter (fun b => (b ∩ a).Nonempty)
  let other (x : Fin 13) := (T.filter (fun b => x ∈ b)).erase a
  have hother (x : Fin 13) (hx : x ∈ a) : (other x).card ≤ 5 := by
    have h := triple_pencil T hsize hlin x
    have ham : a ∈ T.filter (fun b => x ∈ b) := Finset.mem_filter.mpr ⟨ha, hx⟩
    change ((T.filter (fun b => x ∈ b)).erase a).card ≤ 5
    rw [Finset.card_erase_of_mem ham]
    omega
  have hsub : M.erase a ⊆ a.biUnion other := by
    intro b hb
    obtain ⟨hne, hbM⟩ := Finset.mem_erase.mp hb
    obtain ⟨hbT, x, hxb⟩ := Finset.mem_filter.mp hbM
    obtain ⟨hx, hxa⟩ := Finset.mem_inter.mp hxb
    exact Finset.mem_biUnion.mpr ⟨x, hxa,
      Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hbT, hx⟩⟩⟩
  have hrest : (M.erase a).card ≤ 15 := calc
    _ ≤ (a.biUnion other).card := Finset.card_le_card hsub
    _ ≤ a.card * 5 := Finset.card_biUnion_le_card_mul a other 5 hother
    _ = 15 := by rw [hsize a ha]
  have hnon : a.Nonempty := Finset.card_pos.mp (by simp [hsize a ha])
  have haM : a ∈ M := Finset.mem_filter.mpr ⟨ha, by simpa using hnon⟩
  have hcard := Finset.card_erase_add_one haM
  change M.card ≤ 16
  omega

lemma cross_nine (T : Finset (Finset (Fin 13))) (hsize : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    {a b : Finset (Fin 13)} (ha : a ∈ T) (hb : b ∈ T) (hab : Disjoint a b) :
    (T.filter (fun c => (c ∩ a).Nonempty ∧ (c ∩ b).Nonempty)).card ≤ 9 := by
  classical
  let S := T.filter (fun c => (c ∩ a).Nonempty ∧ (c ∩ b).Nonempty)
  let pick (s : Finset (Fin 13)) : Fin 13 := if h : s.Nonempty then Classical.choose h else 0
  have pick_mem {s : Finset (Fin 13)} (h : s.Nonempty) : pick s ∈ s := by
    simpa only [pick, dif_pos h] using Classical.choose_spec h
  let f (c : Finset (Fin 13)) : Fin 13 × Fin 13 := (pick (c ∩ a), pick (c ∩ b))
  have spec {c : Finset (Fin 13)} (hc : c ∈ S) :
      (f c).1 ∈ c ∧ (f c).1 ∈ a ∧ (f c).2 ∈ c ∧ (f c).2 ∈ b := by
    obtain ⟨_, hca, hcb⟩ := Finset.mem_filter.mp hc
    have hx := Finset.mem_inter.mp (pick_mem hca)
    have hy := Finset.mem_inter.mp (pick_mem hcb)
    exact ⟨hx.1, hx.2, hy.1, hy.2⟩
  calc
    S.card ≤ (a.product b).card := by
      apply Finset.card_le_card_of_injOn f
      · intro c hc
        obtain ⟨_, hxa, _, hyb⟩ := spec hc
        exact Finset.mem_product.mpr ⟨hxa, hyb⟩
      · intro c hc d hd heq
        by_contra hne
        obtain ⟨hxc, hxa, hyc, hyb⟩ := spec hc
        obtain ⟨hxd, _, hyd, _⟩ := spec hd
        have he : f c = f d := heq
        have hcap := hlin c (Finset.mem_filter.mp hc).1 d (Finset.mem_filter.mp hd).1 hne
        have hx : (f c).1 ∈ c ∩ d := Finset.mem_inter.mpr ⟨hxc, by simpa only [he] using hxd⟩
        have hy : (f c).2 ∈ c ∩ d := Finset.mem_inter.mpr ⟨hyc, by simpa only [he] using hyd⟩
        have hxy := Finset.card_le_one.mp hcap (f c).1 hx (f c).2 hy
        exact Finset.disjoint_left.mp hab hxa (by simpa only [hxy] using hyb)
    _ = 9 := by simp [Finset.card_product, hsize a ha, hsize b hb]

lemma triple_intersecting_seven (T : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    (allmeet : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).Nonempty) :
    T.card ≤ 7 := by
  classical
  by_cases common : ∃ x : Fin 13, ∀ a ∈ T, x ∈ a
  · obtain ⟨x, hx⟩ := common
    have heq : T.filter (fun a => x ∈ a) = T := by
      ext a
      exact ⟨fun h => (Finset.mem_filter.mp h).1, fun h => Finset.mem_filter.mpr ⟨h, hx a h⟩⟩
    have hdeg := triple_pencil T hsize hlin x
    rw [heq] at hdeg
    omega
  · have avoid (x : Fin 13) : ∃ g ∈ T, x ∉ g := by
      by_contra h
      apply common
      refine ⟨x, ?_⟩
      intro a ha
      by_contra hx
      exact h ⟨a, ha, hx⟩
    have uniquePair (x y : Fin 13) (hxy : x ≠ y) :
        (T.filter (fun a => x ∈ a ∧ y ∈ a)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      by_contra hab
      obtain ⟨haT, hxa, hya⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbT, hxb, hyb⟩ := Finset.mem_filter.mp hb
      exact hxy (Finset.card_le_one.mp (hlin a haT b hbT hab)
        x (Finset.mem_inter.mpr ⟨hxa, hxb⟩) y (Finset.mem_inter.mpr ⟨hya, hyb⟩))
    have degree (x : Fin 13) : (T.filter (fun a => x ∈ a)).card ≤ 3 := by
      obtain ⟨g, hg, hxg⟩ := avoid x
      let B := fun y : Fin 13 => T.filter (fun a => x ∈ a ∧ y ∈ a)
      have sub : T.filter (fun a => x ∈ a) ⊆ g.biUnion B := by
        intro a ha
        obtain ⟨haT, hxa⟩ := Finset.mem_filter.mp ha
        have hne : a ≠ g := fun h => hxg (h ▸ hxa)
        obtain ⟨y, hy⟩ := allmeet a haT g hg hne
        obtain ⟨hya, hyg⟩ := Finset.mem_inter.mp hy
        exact Finset.mem_biUnion.mpr ⟨y, hyg, Finset.mem_filter.mpr ⟨haT, hxa, hya⟩⟩
      have atMostOne (y : Fin 13) (hy : y ∈ g) : (B y).card ≤ 1 := by
        apply uniquePair x y
        intro h
        exact hxg (h.symm ▸ hy)
      calc
        _ ≤ (g.biUnion B).card := Finset.card_le_card sub
        _ ≤ g.card * 1 := Finset.card_biUnion_le_card_mul g B 1 atMostOne
        _ = 3 := by simp [hsize g hg]
    obtain ⟨g, hg, _⟩ := avoid 0
    let D := fun x : Fin 13 => (T.filter (fun a => x ∈ a)).erase g
    have coverOthers : T.erase g ⊆ g.biUnion D := by
      intro a ha
      obtain ⟨hag, haT⟩ := Finset.mem_erase.mp ha
      obtain ⟨x, hx⟩ := allmeet a haT g hg hag
      obtain ⟨hxa, hxg⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_biUnion.mpr ⟨x, hxg,
        Finset.mem_erase.mpr ⟨hag, Finset.mem_filter.mpr ⟨haT, hxa⟩⟩⟩
    have atMostTwo (x : Fin 13) (hx : x ∈ g) : (D x).card ≤ 2 := by
      have hgin : g ∈ T.filter (fun a => x ∈ a) := Finset.mem_filter.mpr ⟨hg, hx⟩
      change ((T.filter (fun a => x ∈ a)).erase g).card ≤ 2
      rw [Finset.card_erase_of_mem hgin]
      have hd := degree x
      omega
    have herase : (T.erase g).card ≤ 6 := calc
      _ ≤ (g.biUnion D).card := Finset.card_le_card coverOthers
      _ ≤ g.card * 2 := Finset.card_biUnion_le_card_mul g D 2 atMostTwo
      _ = 6 := by rw [hsize g hg]
    rw [Finset.card_erase_of_mem hg] at herase
    omega

lemma triple_cross_cut (T : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    (A B : Finset (Finset (Fin 13))) (hAT : A ⊆ T) (hBT : B ⊆ T)
    (sep : Disjoint A B) (large : 19 ≤ A.card + B.card) (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, Disjoint a b := by
  classical
  let U := A ∪ B
  have hUT : U ⊆ T := Finset.union_subset hAT hBT
  have hlarge : 19 ≤ U.card := by
    simpa only [U, Finset.card_union_of_disjoint sep] using large
  have partner (a : Finset (Fin 13)) (haU : a ∈ U) : ∃ b ∈ U, Disjoint a b := by
    by_contra hn
    have hsub : U ⊆ U.filter (fun b => (b ∩ a).Nonempty) := by
      intro b hbU
      refine Finset.mem_filter.mpr ⟨hbU, Finset.not_disjoint_iff_nonempty_inter.mp ?_⟩
      exact fun hba => hn ⟨b, hbU, hba.symm⟩
    have hmeet := triple_meets_bound U (fun c hc => hsize c (hUT hc))
      (fun c hc d hd => hlin c (hUT hc) d (hUT hd)) haU
    have hle := (Finset.card_le_card hsub).trans hmeet
    omega
  have side_bound (X Y : Finset (Finset (Fin 13))) (hU : U = X ∪ Y) (hYT : Y ⊆ T)
      (hx : X.Nonempty) (cross : ∀ x ∈ X, ∀ y ∈ Y, ¬ Disjoint x y) : Y.card ≤ 9 := by
    obtain ⟨a, haX⟩ := hx
    have haU : a ∈ U := by rw [hU]; exact Finset.mem_union.mpr (Or.inl haX)
    obtain ⟨b, hbU, hab⟩ := partner a haU
    have hbXY : b ∈ X ∪ Y := by rwa [← hU]
    have hbX : b ∈ X := (Finset.mem_union.mp hbXY).resolve_right (fun hy => cross a haX b hy hab)
    have hsub : Y ⊆ T.filter (fun c => (c ∩ a).Nonempty ∧ (c ∩ b).Nonempty) := by
      intro c hc
      refine Finset.mem_filter.mpr ⟨hYT hc, ?_, ?_⟩
      · exact Finset.not_disjoint_iff_nonempty_inter.mp (fun h => cross a haX c hc h.symm)
      · exact Finset.not_disjoint_iff_nonempty_inter.mp (fun h => cross b hbX c hc h.symm)
    exact (Finset.card_le_card hsub).trans (cross_nine T hsize hlin (hUT haU) (hUT hbU) hab)
  by_contra hn
  have hB := side_bound A B rfl hBT ha (fun a haA b hbB h => hn ⟨a, haA, b, hbB, h⟩)
  have hA := side_bound B A (Finset.union_comm A B) hAT hb
    (fun b hbB a haA h => hn ⟨a, haA, b, hbB, h.symm⟩)
  omega

lemma exists_padded_graph (T : Finset (Finset (Fin 13))) (d : ℕ)
    (hsize : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ G : SimpleGraph (↑T ⊕ Fin d),
      (∀ x y : ↑T, G.Adj (Sum.inl x) (Sum.inl y) → Disjoint x.val y.val) ∧
      (∀ S : Finset (↑T ⊕ Fin d), (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y) → S.card ≤ 7) ∧
      (∀ X Y : Finset (↑T ⊕ Fin d), Disjoint X Y → 19 ≤ X.card + Y.card →
        X.Nonempty → Y.Nonempty → ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y) := by
  classical
  let block : (↑T ⊕ Fin d) → Finset (Fin 13)
    | .inl a => a.val
    | .inr _ => ∅
  let G : SimpleGraph (↑T ⊕ Fin d) :=
    { Adj := fun x y => x ≠ y ∧ Disjoint (block x) (block y)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let paddedOriginals (S : Finset (↑T ⊕ Fin d)) : Finset (Finset (Fin 13)) :=
    S.toLeft.map ⟨Subtype.val, Subtype.val_injective⟩

  have mem_paddedOriginals
      {S : Finset (↑T ⊕ Fin d)} {a : Finset (Fin 13)} :
      a ∈ paddedOriginals S ↔ ∃ ha : a ∈ T, Sum.inl (⟨a, ha⟩ : ↑T) ∈ S := by
    constructor
    · intro ha
      obtain ⟨x, hx, he⟩ := Finset.mem_map.mp ha
      change x.val = a at he
      subst a
      exact ⟨x.property, Finset.mem_toLeft.mp hx⟩
    · rintro ⟨ha, hx⟩
      exact Finset.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_toLeft.mpr hx, rfl⟩
  have paddedOriginals_subset
      (S : Finset (↑T ⊕ Fin d)) : paddedOriginals S ⊆ T := by
    intro a ha
    obtain ⟨h, _⟩ := mem_paddedOriginals.mp ha
    exact h
  have paddedOriginals_card
      (S : Finset (↑T ⊕ Fin d)) (h : ¬ S.toRight.Nonempty) : (paddedOriginals S).card = S.card := by
    have hzero : S.toRight.card = 0 := by
      by_contra hn
      exact h (Finset.card_pos.mp (Nat.pos_of_ne_zero hn))
    have hc : S.toLeft.card + S.toRight.card = S.card := Finset.card_toLeft_add_card_toRight
    simpa only [paddedOriginals, Finset.card_map, hzero, Nat.add_zero] using hc
  refine ⟨G, (fun _ _ hadj => hadj.2), ?_, ?_⟩
  · intro S indep
    by_cases hd : S.toRight.Nonempty
    · obtain ⟨i, hi⟩ := hd
      have hiS : Sum.inr i ∈ S := Finset.mem_toRight.mp hi
      have sub : S ⊆ {Sum.inr i} := by
        intro x hx
        apply Finset.mem_singleton.mpr
        by_contra hne
        exact indep x hx _ hiS hne ⟨hne, by simp [block]⟩
      exact (Finset.card_le_card sub).trans (by simp)
    · rw [← paddedOriginals_card S hd]
      apply triple_intersecting_seven (paddedOriginals S)
        (fun a ha => hsize a (paddedOriginals_subset S ha))
        (fun a ha b hb => hlin a (paddedOriginals_subset S ha) b (paddedOriginals_subset S hb))
      intro a ha b hb hab
      obtain ⟨haT, haS⟩ := mem_paddedOriginals.mp ha
      obtain ⟨hbT, hbS⟩ := mem_paddedOriginals.mp hb
      have hne : (Sum.inl (⟨a, haT⟩ : ↑T) : ↑T ⊕ Fin d) ≠ Sum.inl (⟨b, hbT⟩ : ↑T) :=
        fun h => hab (congrArg block h)
      exact Finset.not_disjoint_iff_nonempty_inter.mp (fun h => indep _ haS _ hbS hne ⟨hne, h⟩)
  · intro X Y sep large hx hy
    have ne {x y : ↑T ⊕ Fin d} (hxX : x ∈ X) (hyY : y ∈ Y) : x ≠ y := by
      rintro rfl
      exact Finset.disjoint_left.mp sep hxX hyY
    by_cases hxD : X.toRight.Nonempty
    · obtain ⟨i, hi⟩ := hxD
      have hiX : Sum.inr i ∈ X := Finset.mem_toRight.mp hi
      obtain ⟨y, hyY⟩ := hy
      exact ⟨_, hiX, y, hyY, ne hiX hyY, by simp [block]⟩
    by_cases hyD : Y.toRight.Nonempty
    · obtain ⟨i, hi⟩ := hyD
      have hiY : Sum.inr i ∈ Y := Finset.mem_toRight.mp hi
      obtain ⟨x, hxX⟩ := hx
      exact ⟨x, hxX, _, hiY, ne hxX hiY, by simp [block]⟩
    have hX := paddedOriginals_card X hxD
    have hY := paddedOriginals_card Y hyD
    have dis : Disjoint (paddedOriginals X) (paddedOriginals Y) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨_, haX⟩ := mem_paddedOriginals.mp ha
      obtain ⟨_, haY⟩ := mem_paddedOriginals.mp hb
      exact Finset.disjoint_left.mp sep haX haY
    obtain ⟨a, ha, b, hb, hab⟩ := triple_cross_cut T hsize hlin (paddedOriginals X) (paddedOriginals Y)
      (paddedOriginals_subset X) (paddedOriginals_subset Y) dis (by simpa only [hX, hY] using large)
      (Finset.card_pos.mp (by rw [hX]; exact Finset.card_pos.mpr hx))
      (Finset.card_pos.mp (by rw [hY]; exact Finset.card_pos.mpr hy))
    obtain ⟨_, haX⟩ := mem_paddedOriginals.mp ha
    obtain ⟨_, hbY⟩ := mem_paddedOriginals.mp hb
    exact ⟨_, haX, _, hbY, ne haX hbY, hab⟩

lemma components_le_of_independence {V : Type} [Fintype V] (G : SimpleGraph V)
    (alpha : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y) → S.card ≤ 7)
    (u : Set V) : ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard ≤ 7 := by
  classical
  let H := (⊤ : G.Subgraph).deleteVerts u
  let C : Set H.coe.ConnectedComponent := H.coe.oddComponents
  let rep (c : H.coe.ConnectedComponent) : V := c.out.val
  have mk_rep (c : H.coe.ConnectedComponent) : H.coe.connectedComponentMk c.out = c := c.out_eq
  have inj : Function.Injective rep := by
    intro c d h
    have hout : c.out = d.out := Subtype.ext h
    exact (mk_rep c).symm.trans ((congrArg H.coe.connectedComponentMk hout).trans (mk_rep d))
  let S := C.toFinite.toFinset.image rep
  have hind : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y := by
    intro x hx y hy hxy hadj
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy
    have he : H.coe.Adj c.out d.out := SimpleGraph.Subgraph.deleteVerts_adj.mpr
      ⟨trivial, c.out.property.2, trivial, d.out.property.2, hadj⟩
    have heq := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj he
    exact hxy (congrArg rep ((mk_rep c).symm.trans (heq.trans (mk_rep d))))
  calc
    C.ncard = C.toFinite.toFinset.card := Set.ncard_eq_toFinset_card C C.toFinite
    _ = S.card := (Finset.card_image_of_injective C.toFinite.toFinset inj).symm
    _ ≤ 7 := alpha S hind

lemma remaining_card {V : Type} [Fintype V] (G : SimpleGraph V) (u : Set V) :
    Nat.card ((⊤ : G.Subgraph).deleteVerts u).verts = Nat.card V - u.ncard := by
  classical
  rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, Nat.card_coe_set_eq]
  have disj : Disjoint ((Set.univ : Set V) \ u) u :=
    Set.disjoint_left.mpr fun _ hx hu => hx.2 hu
  have htotal := Set.ncard_union_eq disj (Set.toFinite _) (Set.toFinite _)
  rw [Set.sdiff_union_of_subset (Set.subset_univ u), Set.ncard_univ] at htotal
  omega

lemma perfect_of_component_bounds {V : Type} [Fintype V] (G : SimpleGraph V)
    (even : Even (Nat.card V))
    (small : ∀ u : Set V, u.ncard ≤ 5 → ((⊤ : G.Subgraph).deleteVerts u).coe.Preconnected)
    (few : ∀ u : Set V, ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard ≤ 7) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  apply SimpleGraph.tutte.mpr
  intro u hviol
  let H := ((⊤ : G.Subgraph).deleteVerts u).coe
  change u.ncard < H.oddComponents.ncard at hviol
  have alternatives :
      (u.ncard = 0 ∧ H.oddComponents.ncard = 1) ∨
      (u.ncard = 6 ∧ H.oddComponents.ncard = 7) := by
    by_cases hs : u.ncard ≤ 5
    · have hconn : H.Preconnected := small u hs
      letI : Subsingleton H.ConnectedComponent := hconn.subsingleton_connectedComponent
      letI : Fintype H.ConnectedComponent := Fintype.ofFinite _
      have hone : H.oddComponents.ncard ≤ 1 := by
        rw [Set.ncard_eq_toFinset_card']
        exact Finset.card_le_one.mpr (fun a _ b _ => Subsingleton.elim a b)
      exact Or.inl ⟨by omega, by omega⟩
    · have hseven : H.oddComponents.ncard ≤ 7 := few u
      exact Or.inr ⟨by omega, by omega⟩
  have hodd : Odd H.oddComponents.ncard := by
    rcases alternatives with ⟨_, h⟩ | ⟨_, h⟩
    · exact ⟨0, by omega⟩
    · exact ⟨3, by omega⟩
  have hleft : Odd (Nat.card ((⊤ : G.Subgraph).deleteVerts u).verts) :=
    (SimpleGraph.odd_ncard_oddComponents H).mp hodd
  obtain ⟨j, hj⟩ := hleft
  obtain ⟨k, hk⟩ := even
  have hc := remaining_card G u
  rcases alternatives with ⟨hu, _⟩ | ⟨hu, _⟩ <;> omega

lemma survivors_preconnected {V : Type} [Fintype V] (G : SimpleGraph V)
    (largeCuts : ∀ (X Y : Finset V), Disjoint X Y → 19 ≤ X.card + Y.card →
      X.Nonempty → Y.Nonempty → ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y)
    (size : 24 ≤ Nat.card V) (u : Set V) (small : u.ncard ≤ 5) :
    ((⊤ : G.Subgraph).deleteVerts u).coe.Preconnected := by
  classical
  let H := (⊤ : G.Subgraph).deleteVerts u
  letI : Fintype H.verts := Fintype.ofFinite _
  change H.coe.Preconnected
  intro a b
  by_contra hab
  let A : Finset H.verts := Finset.univ.filter (H.coe.Reachable a)
  let B : Finset H.verts := Finset.univ \ A
  let emb : H.verts ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have ha : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hb : b ∈ B := Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, fun h => hab (Finset.mem_filter.mp h).2⟩
  have hdisj : Disjoint (A.map emb) (B.map emb) := by
    apply (Finset.disjoint_map emb).mpr
    apply Finset.disjoint_left.mpr
    intro z hzA hzB
    exact (Finset.mem_sdiff.mp hzB).2 hzA
  have hsize : 19 ≤ (A.map emb).card + (B.map emb).card := by
    have htotal : B.card + A.card = Fintype.card H.verts := by
      simpa only [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    have hrem : Nat.card H.verts = Nat.card V - u.ncard := remaining_card G u
    have hbound : 19 ≤ Nat.card H.verts := by omega
    rw [Nat.card_eq_fintype_card] at hbound
    simp only [Finset.card_map]
    omega
  obtain ⟨x, hx, y, hy, hadj⟩ := largeCuts (A.map emb) (B.map emb) hdisj hsize
    ⟨emb a, (Finset.mem_map' emb).mpr ha⟩ ⟨emb b, (Finset.mem_map' emb).mpr hb⟩
  obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
  have hedge : H.coe.Adj x' y' := SimpleGraph.Subgraph.Adj.coe <|
    SimpleGraph.Subgraph.deleteVerts_adj.mpr
      ⟨by trivial, x'.2.2, by trivial, y'.2.2, hadj⟩
  have hreachesX : H.coe.Reachable a x' := (Finset.mem_filter.mp hx').2
  have hreach : H.coe.Reachable a y' := hreachesX.trans hedge.reachable
  exact (Finset.mem_sdiff.mp hy').2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩)

lemma perfect_pair_labels {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hk : Fintype.card V = 2 * k) (M : G.Subgraph) (hm : M.IsPerfectMatching) :
    ∃ c : V → Fin k, (∀ x y, x ≠ y → c x = c y → G.Adj x y) ∧
      ∀ j, (Finset.univ.filter (fun x => c x = j)).card ≤ 2 := by
  classical
  letI : Fintype M.edgeSet := Fintype.ofFinite _
  let edge (x : V) : M.edgeSet := hm.1.toEdge ⟨x, hm.2 x⟩
  have incident (x : V) : x ∈ (edge x : Sym2 V) :=
    hm.1.mem_coe_toEdge (hm.2 x)
  have fiber : ∀ e : M.edgeSet, (Finset.univ.filter (fun x => edge x = e)).card = 2 := by
    rintro ⟨⟨u, v⟩, huv⟩
    change M.Adj u v at huv
    have endpoints : Finset.univ.filter (fun x => edge x = ⟨s(u, v), huv⟩) =
        ({u, v} : Finset V) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        have hmem := incident x
        rw [hx] at hmem
        exact Sym2.mem_iff.mp hmem
      · rintro (rfl | rfl)
        · exact hm.1.toEdge_eq_of_adj huv
        · exact (hm.1.toEdge_eq_toEdge_of_adj huv).symm.trans (hm.1.toEdge_eq_of_adj huv)
    rw [endpoints]
    exact Finset.card_pair huv.ne
  have htotal : Fintype.card M.edgeSet * 2 = Fintype.card V := by
    simpa [fiber] using
      (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset V)
        (Finset.univ : Finset M.edgeSet) edge)
  let label : M.edgeSet ≃ Fin k := Fintype.equivFinOfCardEq (by omega)
  refine ⟨fun x => label (edge x), ?_, ?_⟩
  · intro x y hne hsame
    have heq : edge x = edge y := label.injective hsame
    have hy : y ∈ (edge x : Sym2 V) := by rw [heq]; exact incident y
    have hval := (Sym2.mem_and_mem_iff hne).mp ⟨incident x, hy⟩
    have hmem := (edge x).property
    rw [hval] at hmem
    exact M.adj_sub (SimpleGraph.Subgraph.mem_edgeSet.mp hmem)
  · intro j
    obtain ⟨e, rfl⟩ := label.surjective j
    simpa only [label.injective.eq_iff] using (fiber e).le

lemma group_triples (T : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : Finset (Fin 13) → Fin 13,
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∧
      (∀ j, (T.filter (fun b => c b = j)).card ≤ 2) ∧
      (T.card ≤ 24 → ∀ a ∈ T, c a ≠ (12 : Fin 13)) := by
  classical
  by_cases he : T = ∅
  · subst T
    exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  have hn : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  have hmax := triple_count_bound T hsize hlin
  let k : ℕ := if T.card ≤ 24 then 12 else 13
  let d := 2*k - T.card
  have bounds : 12 ≤ k ∧ k ≤ 13 ∧ T.card ≤ 2*k := by
    by_cases h : T.card ≤ 24 <;> simp [k, h] <;> omega
  obtain ⟨G, originals, independent, crossing⟩ := exists_padded_graph T d hsize hlin
  have cardV : Fintype.card (↑T ⊕ Fin d) = 2*k := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    dsimp [d]
    omega
  have natV : Nat.card (↑T ⊕ Fin d) = 2*k := by rwa [Nat.card_eq_fintype_card]
  have ev : Even (Nat.card (↑T ⊕ Fin d)) := ⟨k, by omega⟩
  have small : ∀ u : Set (↑T ⊕ Fin d), u.ncard ≤ 5 →
      ((⊤ : G.Subgraph).deleteVerts u).coe.Preconnected :=
    survivors_preconnected G crossing (by omega)
  have few := components_le_of_independence G independent
  obtain ⟨M, hM⟩ := perfect_of_component_bounds G ev small few
  obtain ⟨label, paired, twice⟩ := perfect_pair_labels G k cardV M hM
  obtain ⟨a₀, ha₀⟩ := hn
  let lift (a : Finset (Fin 13)) : ↑T := if h : a ∈ T then ⟨a, h⟩ else ⟨a₀, ha₀⟩
  have lift_val (a : Finset (Fin 13)) (ha : a ∈ T) : (lift a).val = a := by
    simp [lift, ha]
  let real (a : Finset (Fin 13)) : ↑T ⊕ Fin d := Sum.inl (lift a)
  have real_inj : Set.InjOn real (↑T : Set (Finset (Fin 13))) := by
    intro a ha b hb he
    have hs : (Sum.inl (lift a) : ↑T ⊕ Fin d) = Sum.inl (lift b) := he
    have hl : lift a = lift b := Sum.inl.inj hs
    simpa only [lift_val a ha, lift_val b hb] using congrArg Subtype.val hl
  let c (a : Finset (Fin 13)) : Fin 13 :=
    ⟨(label (real a)).val, (label (real a)).isLt.trans_le bounds.2.1⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · intro a ha b hb hab hmeet same
    have different : real a ≠ real b := fun eq => hab (real_inj ha hb eq)
    have lab : label (real a) = label (real b) := Fin.ext (congrArg Fin.val same)
    have adj := paired (real a) (real b) different lab
    have hdis : Disjoint (lift a).val (lift b).val := originals (lift a) (lift b) adj
    rw [lift_val a ha, lift_val b hb] at hdis
    exact (Finset.not_disjoint_iff_nonempty_inter.mpr hmeet) hdis
  · intro j
    by_cases hj : j.val < k
    · let idx : Fin k := ⟨j.val, hj⟩
      refine le_trans ?_ (twice idx)
      apply Finset.card_le_card_of_injOn real
      · intro a ha
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact Fin.ext (congrArg Fin.val (Finset.mem_filter.mp ha).2)
      · intro a ha b hb eq
        exact real_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 eq
    · have emp : T.filter (fun b => c b = j) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        have hh : (label (real a)).val = j.val := congrArg Fin.val (Finset.mem_filter.mp ha).2
        exact hj (hh ▸ (label (real a)).isLt)
      simp [emp]
  · intro h a _ he
    have hk : k = 12 := if_pos h
    have hh : (label (real a)).val = 12 := congrArg Fin.val he
    have hlt := (label (real a)).isLt
    omega

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1.H1 := by
  classical
  intro residual extendPairs n L hsize hlin hcover hcritical hrange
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
  obtain ⟨hP, hind, _, _, hQmax⟩ :=
    block_geometry L sizes hlin hcover small hQ
  have tmem {b} (hb : b ∈ T) : b ∈ L := (Finset.mem_filter.mp hb).1
  obtain ⟨c, hct, hcf, hcr⟩ := group_triples T (fun _ hb => (Finset.mem_filter.mp hb).2)
    (fun a ha b hb => hlin a (tmem ha) b (tmem hb))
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
    (fun hne => hcr ((hQmax hne).trans (by decide : 22 ≤ 24)))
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
