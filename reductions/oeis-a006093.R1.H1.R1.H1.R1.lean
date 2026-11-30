import OMAReductions.R_oeis_a006093_R1_H1_R1

/-!
For a prime P = 2q+1 with q an odd prime, the last prime below 4q+1
can use the factor q at most once. Hence, if P has index u at or
before the terminal endpoint t, the later block must start after u.
The number of remaining slots is at most t-u; it bounds the size of
both earlier endpoint denominators even when the later start is unknown.
-/
open Finset OMA.S_oeis_a006093
open scoped BigOperators

namespace OMA.R_oeis_a006093_R1_H1_R1_H1_R1

private lemma base_pos (k : ℕ) : 0 < Nat.nth Nat.Prime (k-1)-1 := by
  have hp := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k-1)).two_le
  change 2 ≤ Nat.nth Nat.Prime (k-1) at hp
  omega

private lemma base_strict {k l : ℕ} (hk : 0 < k) (hkl : k < l) :
    Nat.nth Nat.Prime (k-1)-1 < Nat.nth Nat.Prime (l-1)-1 := by
  have h := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    (show k-1 < l-1 by omega)
  change Nat.nth Nat.Prime (k-1) < Nat.nth Nat.Prime (l-1) at h
  have hp := base_pos k
  omega

private abbrev denom (r : ℕ) := Nat.nth Nat.Prime (r-1)-1

private lemma only_multiple {u t l q : ℕ} (hu : 0 < u) (hl : 0 < l) (hlt : l ≤ t)
    (hq : q.Prime) (hq2 : 2 < q) (du : denom u = 2*q) (last : denom t < 4*q)
    (hd : q ∣ denom l) : l = u := by
  have before : denom l ≤ denom t := by
    rcases hlt.lt_or_eq with h | h
    · exact (base_strict hl h).le
    · rw [h]
  have pos : 0 < denom l := base_pos l
  have plus : Nat.nth Nat.Prime (l-1) = denom l + 1 := by
    have hp := (Nat.prime_nth_prime (l-1)).two_le
    unfold denom
    omega
  obtain ⟨n,hn⟩ := hd
  have small : n ≤ 3 := by
    by_contra! h
    have h4 := Nat.mul_le_mul_left q (show 4 ≤ n by omega)
    omega
  have oddq : q%2=1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hp := (Nat.prime_nth_prime (l-1)).eq_two_or_odd
  have two : n=2 := by
    interval_cases n <;> omega
  rw [two] at hn
  by_contra hne
  rcases lt_or_gt_of_ne hne with lt | gt
  · have h : denom l < denom u := base_strict hl lt
    omega
  · have h : denom u < denom l := base_strict hu gt
    omega

private lemma before_later {i j s t u q : ℕ} (hi : 0<i) (hij : i≤j) (hjs : j<s)
    (hu : 0<u) (hut : u≤t) (hq : q.Prime) (hq2 : 2<q)
    (du : denom u=2*q) (last : denom t<4*q)
    (support : ∀ k ∈ Icc i j ∪ Icc s t, denom k ∣ ((Icc i j ∪ Icc s t).erase k).lcm denom) :
    u < s := by
  by_contra! hsu
  let A := (Icc i j ∪ Icc s t).erase u
  have mem : u ∈ Icc i j ∪ Icc s t := mem_union_right _ (mem_Icc.mpr ⟨hsu,hut⟩)
  have divu : q ∣ denom u := ⟨2, by omega⟩
  have divl : q ∣ A.lcm denom := divu.trans (support u mem)
  have divp : q ∣ ∏ r ∈ A, denom r := divl.trans (Finset.lcm_dvd (fun r hr => dvd_prod_of_mem denom hr))
  obtain ⟨r,hr,hd⟩ := hq.prime.dvd_finset_prod_iff _ |>.mp divp
  have hmem : r ∈ Icc i j ∪ Icc s t := (mem_erase.mp hr).2
  have bounds : 0<r ∧ r≤t := by
    rcases mem_union.mp hmem with left | right
    · obtain ⟨h1,h2⟩ := mem_Icc.mp left
      omega
    · obtain ⟨h1,h2⟩ := mem_Icc.mp right
      omega
  exact (mem_erase.mp hr).1 (only_multiple hu bounds.1 bounds.2 hq hq2 du last hd)

def H1 : Prop :=
  ∀ i j s t : ℕ, 0 < i → i ≤ j → j < s → s ≤ t →
    let a (k : ℕ) := Nat.nth Nat.Prime (k-1)-1
    (∀ k ∈ Icc i j ∪ Icc s t, a k ∣ ((Icc i j ∪ Icc s t).erase k).lcm a) →
    a s ≤ (t+1-s)*a i →
    (j+1-i)*a s ≤ (t+1-s)*a j →
    (¬ ∃ u q : ℕ, 0<u ∧ u≤t ∧ q.Prime ∧ 2<q ∧ a u=2*q ∧ a t<4*q) →
    intervalSum (-1) 1 i j ≠ intervalSum (-1) 1 s t

def H2 : Prop :=
  ∀ i j s t : ℕ, 0 < i → i ≤ j → j < s → s ≤ t →
    let a (k : ℕ) := Nat.nth Nat.Prime (k-1)-1
    (∀ k ∈ Icc i j ∪ Icc s t, a k ∣ ((Icc i j ∪ Icc s t).erase k).lcm a) →
    a s ≤ (t+1-s)*a i →
    (j+1-i)*a s ≤ (t+1-s)*a j →
    ∀ u q : ℕ, 0<u → u≤t → q.Prime → 2<q → a u=2*q → a t<4*q →
    u<s → a u<(t-u)*a i → (j+1-i)*(a u+1)≤(t-u)*a j →
    intervalSum (-1) 1 i j ≠ intervalSum (-1) 1 s t

theorem main : H1 → H2 → OMA.R_oeis_a006093_R1_H1_R1.H1 := by
  classical
  intro uncovered covered i j s t hi hij hjs hst a support end1 end2
  by_cases exists_anchor : ∃ u q : ℕ, 0<u ∧ u≤t ∧ q.Prime ∧ 2<q ∧ a u=2*q ∧ a t<4*q
  · obtain ⟨u,q,hu,hut,hq,hq2,du,last⟩ := exists_anchor
    have us := before_later hi hij hjs hu hut hq hq2 du last support
    have lt : a u < a s := base_strict hu us
    have len : t+1-s ≤ t-u := by omega
    have one := end1.trans (Nat.mul_le_mul_right (a i) len)
    have two := end2.trans (Nat.mul_le_mul_right (a j) len)
    exact covered i j s t hi hij hjs hst support end1 end2 u q hu hut hq hq2 du last
      us (lt.trans_le one) ((Nat.mul_le_mul_left (j+1-i) (show a u+1≤a s by omega)).trans two)
  · exact uncovered i j s t hi hij hjs hst support end1 end2 exists_anchor

end OMA.R_oeis_a006093_R1_H1_R1_H1_R1
