import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2
import Mathlib

/-! For a unitary perfect number, let R consist of the odd primes which occur at least twice,
and let P consist of the odd primes which occur once. The least member of P is at most
(256 * 3 ^ R.card)^2. If the least member exceeds 262144, then some z in R is less than
4 * R.card^2. The proof counts the endpoints of chains of simple primes with a finite
product of geometric sums over precisely the allowed prime divisors.

The divisor-product identity, parity argument and simple-prime divisibility facts are
adapted from the repository's Erdos1052.erdos_1052.R1.H2.R1.H1.R1. The path and
product-loss estimates are adapted from its descendant ending H2.R1.H1.R2.H4.R3.H1.R3. -/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R4

open Finset
open scoped BigOperators Classical

private theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

private theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

private theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

private theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

private theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

private theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

private theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

private theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

private theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs


private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)


private theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

private theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

private theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h


private theorem kernel_balance {n : ℕ} {N : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ N → n.factorization r = 1) :
    (2 ^ n.factorization 2 + 1) *
        (∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z)) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (p + 1) =
      2 ^ (n.factorization 2 + 1) *
        (∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  have hself := prod_primeFactors_pow_self hn0
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  rw [← Finset.mul_prod_erase _ _ h2mem,
    ← Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2) (fun r => r ∈ N)] at hprod hself
  have hPs : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), n.factorization p = 1 :=
    fun p hp => by
      obtain ⟨h1, hpN⟩ := Finset.mem_filter.mp hp
      exact hs p (Finset.mem_of_mem_erase h1) (Finset.ne_of_mem_erase h1) hpN
  have e1 : ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (1 + p ^ n.factorization p) =
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (p + 1) :=
    Finset.prod_congr rfl fun p hp => by rw [hPs p hp, pow_one, add_comm]
  have e2 : ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p ^ n.factorization p =
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p :=
    Finset.prod_congr rfl fun p hp => by rw [hPs p hp, pow_one]
  rw [e1] at hprod
  rw [e2] at hself
  rw [pow_succ]
  linarith


private theorem two_dvd_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  by_contra h2
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun e => h2 (e ▸ Nat.dvd_of_mem_primeFactors hp)
    have hpo : Odd p := hpp.odd_of_ne_two hp2
    have := (hpo.pow (n := n.factorization p)).add_one
    rw [add_comm]
    exact even_iff_two_dvd.mp this
  have h2k : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra hc
    have h4 : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 (by omega)).trans h2k
    norm_num at h4
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with hc | hc
  · have h0 : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    have hself := prod_primeFactors_pow_self hn0
    rw [h0, Finset.prod_empty] at hprod hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hself := prod_primeFactors_pow_self hn0
    rw [hp, Finset.prod_singleton] at hprod hself
    have h1 : n = 1 := by omega
    rw [h1] at hp
    simp at hp


private theorem balance_real {m K K' : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℝ) ^ m) * ((K' : ℝ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℝ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hKq : (0 : ℝ) < K := by exact_mod_cast hK0
  have hY : (0 : ℝ) < ∏ p ∈ P, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℝ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℝ) + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℝ)) = (∏ p ∈ P, ((p : ℝ) + 1)) / ∏ p ∈ P, (p : ℝ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℝ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

private theorem graph {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2)
    (unique : ∀ c ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, c ∣ p+1 → c ∣ r+1 → p=r) :
    ∃ g : ℕ → ℕ, (∀ p ∈ Q, g p ∈ Q → g p ∣ p+1 ∧ g p < p) ∧
      (∀ p ∈ Q, ∀ r ∈ Q, g p ∈ Q → g p=g r → p=r) ∧
      (∀ p ∈ Q, g p ∉ Q ↔ ∀ c ∈ Q, ¬ c ∣ p+1) := by
  classical
  let S := fun p : ℕ => Q.filter (fun c => c ∣ p+1)
  let g := fun p : ℕ => if h : (S p).Nonempty then (S p).min' h else 0
  have hzero : 0 ∉ Q := fun h => Nat.not_prime_zero (hQ _ h).1
  have lift (p : ℕ) (h : (S p).Nonempty) : g p ∈ Q ∧ g p ∣ p+1 := by
    have hm := (S p).min'_mem h
    rw [show g p = (S p).min' h by simp [g,h]]
    exact Finset.mem_filter.mp hm
  have good (p : ℕ) (hg : g p ∈ Q) : g p ∣ p+1 := by
    by_cases h : (S p).Nonempty
    · exact (lift p h).2
    · exact (hzero (by simpa [g,h] using hg)).elim
  refine ⟨g, ?_, ?_, ?_⟩
  · intro p hp hg
    have hd := good p hg
    have hstep := two_mul_le (hQ _ hg).1 (hQ _ hg).2 (hQ _ hp).1 (hQ _ hp).2 hd
    have hge := (hQ _ hg).1.two_le
    exact ⟨hd,by omega⟩
  · intro p hp r hr hg he
    exact unique (g p) hg p hp r hr (good p hg) (he ▸ good r (he ▸ hg))
  · intro p _
    constructor
    · intro hg c hc hd
      exact hg (lift p ⟨c,Finset.mem_filter.mpr ⟨hc,hd⟩⟩).1
    · intro hn hg
      exact hn _ hg (good _ hg)

private theorem path {Q : Finset ℕ} (g : ℕ → ℕ)
    (lo : ∀ p ∈ Q, 2 ≤ p)
    (step : ∀ q ∈ Q, g q ∈ Q → 2*g q ≤ q+1)
    (inj : ∀ q ∈ Q, ∀ r ∈ Q, g q ∈ Q → g q=g r → q=r) :
    ∑ p ∈ Q, 1/((p:ℝ)+1) ≤
      ∑ p ∈ Q.filter (fun p => g p ∉ Q), 2/((p:ℝ)-1) := by
  classical
  let E := Q.filter (fun q => g q ∈ Q)
  let v := fun p : ℕ => 1/((p:ℝ)-1)
  have cl (p : ℕ) (hp : p∈E) : g p ∈ Q := (Finset.mem_filter.mp hp).2
  have hpos (p : ℕ) (hp : p ∈ Q) : 0 < (p:ℝ)-1 := by
    have h : (2:ℝ) ≤ p := by exact_mod_cast lo p hp
    linarith
  have h1 : ∑ p ∈ Q, 1/((p:ℝ)+1) ≤ ∑ p ∈ Q, v p := by
    apply Finset.sum_le_sum
    intro p hp
    exact one_div_le_one_div_of_le (hpos p hp) (by linarith)
  have h2 : ∑ q ∈ E, 2*(v q) ≤ ∑ q ∈ E, v (g q) := by
    apply Finset.sum_le_sum
    intro q hq
    have hq' := (Finset.mem_filter.mp (show q∈Q.filter _ from hq)).1
    have hC := hpos _ (cl _ hq)
    have hQ := hpos q hq'
    have hs : (2:ℝ)*(g q) ≤ q+1 := by exact_mod_cast step q hq' (cl _ hq)
    dsimp [v]
    field_simp
    nlinarith
  have h3 : ∑ q ∈ E, v (g q) ≤ ∑ p ∈ Q,v p := by
    rw [← Finset.sum_image (f:=v) (g:=g)]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.image_subset_iff.mpr cl
      · intro p hp _
        exact (one_div_pos.mpr (hpos p hp)).le
    · intro p hp r hr w
      exact inj p (Finset.mem_filter.mp hp).1 r (Finset.mem_filter.mp hr).1 (cl _ hp) w
  have h4 := Finset.sum_filter_add_sum_filter_not Q (fun p => g p ∈ Q) v
  have h5 := h2.trans h3
  change (∑ q ∈ E,v q) + _ = _ at h4
  rw [← Finset.mul_sum] at h5
  calc ∑ p ∈ Q, 1/((p:ℝ)+1) ≤ ∑ p ∈ Q,v p := h1
    _ ≤ 2* ∑ p ∈ Q.filter (fun p => g p ∉ Q), v p := by linarith
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; dsimp [v]; ring

/-- The relative shortfall of a product is at most the sum of the individual
shortfalls. This is used on the reciprocal of the abundancy identity. -/
private theorem product_loss (P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ 1) :
    1 - (∏ p ∈ P,(1-f p)) ≤ ∑ p ∈ P,f p := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P hx ih =>
    have h := hf x (Finset.mem_insert_self x P)
    have hh (p) (hp : p∈P) := hf p (Finset.mem_insert_of_mem hp)
    have hp : ∏ p ∈ P,(1-f p) ≤ 1 := Finset.prod_le_one (fun p h => by linarith [(hh p h).2]) (fun p h => by linarith [(hh p h).1])
    have prior := ih hh
    rw [Finset.prod_insert hx,Finset.sum_insert hx]
    nlinarith [mul_nonneg h.1 (sub_nonneg.mpr hp)]

/-- Across any finite collection of odd primes, allowing every exponent to be two
still contributes less than 5/4 to the unitary divisor sum divided by the number. -/
private theorem square_budget (R : Finset ℕ) (pr : ∀ p ∈ R, p.Prime ∧ p≠2) :
    (∏ p ∈ R, (1+1/(p:ℚ)^2)) ≤ 5/4 := by
  classical
  let small : Finset ℕ := {3,5,7,11,13,17,19,23,29}
  let f (i : ℕ) : ℚ := if 29 < i ∨ i∈small then 1+1/(i:ℚ)^2 else 1
  have step (x : ℚ) (hx : 0 < x) :
      x/(x+1)*(1+1/(x+1)^2) ≤ (x+1)/(x+2) := by
    have hx1 : 0<x+1 := by linarith
    have hx2 : 0<x+2 := by linarith
    field_simp
    nlinarith only []
  have allN (N : ℕ) : (∏ i ∈ range (30+N), f i) ≤
      (5/4:ℚ)*((29+(N:ℚ))/(30+(N:ℚ))) := by
    induction N with
    | zero => dsimp only [f,small]; decide +kernel
    | succ n ih =>
      rw [show 30+n.succ = (30+n)+1 by omega, prod_range_succ]
      have test : 29 < 30+n ∨ 30+n ∈ small := Or.inl (by omega)
      simp only [f,if_pos test,Nat.cast_add,Nat.cast_ofNat,Nat.cast_succ] at ⊢
      calc
        _ ≤ ((5/4:ℚ)*((29+(n:ℚ))/(30+n)))*(1+1/(30+(n:ℚ))^2) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
        _ = (5/4:ℚ)*(((29+(n:ℚ))/((29+n)+1))*(1+1/((29+n)+1)^2)) := by ring_nf
        _ ≤ (5/4:ℚ)*(((29+(n:ℚ))+1)/((29+n)+2)) := mul_le_mul_of_nonneg_left
          (step (29+(n:ℚ)) (by positivity)) (by norm_num)
        _ = _ := by ring_nf
  let N := R.sup id
  have sub : R ⊆ range (30+N) := by
    intro p h
    have b : p ≤ N := le_sup (f:=id) h
    exact mem_range.mpr (by omega)
  have recog : ∀ x ∈ range 30, x.Prime → x ≠ 2 → x ∈ small := by
    dsimp only [small]
    decide +kernel
  have valid (p : ℕ) (hp : p∈R) : 29 < p ∨ p∈small := by
    rcases lt_or_ge 29 p with h|h
    · exact Or.inl h
    · exact Or.inr (recog p (mem_range.mpr (by omega)) (pr p hp).1 (pr p hp).2)
  calc
    _ = ∏ p ∈ R, f p := prod_congr rfl (fun p h => by simp only [f,if_pos (valid p h)])
    _ ≤ ∏ i ∈ range (30+N), f i := Finset.prod_le_prod_of_subset_of_one_le sub
      (fun i _ => by dsimp only [f]; split_ifs <;> positivity)
      (fun i _ _ => by dsimp only [f]; split_ifs
                       · linarith [show (0:ℚ)≤1/(i:ℚ)^2 by positivity]
                       · exact le_rfl)
    _ ≤ (5/4:ℚ)*((29+(N:ℚ))/(30+(N:ℚ))) := allN N
    _ ≤ 5/4 := by
      have lt1 : (29+(N:ℚ))/(30+(N:ℚ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith

private noncomputable def wt (d : ℕ) : ℝ := 1/Real.sqrt (d:ℝ)

private theorem wt_mul (d e : ℕ) : wt (d*e) = wt d * wt e := by
  unfold wt
  rw [Nat.cast_mul,Real.sqrt_mul (by positivity),one_div_mul_one_div]

private theorem wt_pow (d j : ℕ) : wt (d^j) = (wt d)^j := by
  induction j with
  | zero => simp [wt]
  | succ j ih => rw [pow_succ,wt_mul,ih,pow_succ]

private theorem wt_nonneg (d : ℕ) : 0 ≤ wt d := by unfold wt; positivity

private theorem wt_lt (p : ℕ) (hp : p.Prime) : wt p < 1 := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have s : 1 < Real.sqrt (p:ℝ) := Real.lt_sqrt_of_sq_lt (by simpa using h)
  exact (div_lt_one (by linarith : 0<Real.sqrt (p:ℝ))).mpr s

/-- Separate the full power of one generator from its coprime complement. -/
private theorem smooth_mass (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime)
    (D : Finset ℕ) (sup : ∀ d ∈ D, 0<d ∧ ∀ p, p.Prime → p∣d → p∈P) :
    (∑ d ∈ D, wt d) ≤ ∏ p ∈ P, (1-wt p)⁻¹ := by
  classical
  induction P using Finset.induction_on generalizing D with
  | empty =>
    have sub : D ⊆ {1} := by
      intro d hd
      by_contra hh
      have ne : d≠1 := by simpa using hh
      exact (Finset.notMem_empty _) ((sup d hd).2 _ (Nat.minFac_prime ne) (Nat.minFac_dvd d))
    calc
      _ ≤ ∑ d ∈ ({1}:Finset ℕ), wt d := sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => wt_nonneg d)
      _ = _ := by simp [wt]
  | @insert p P hnot ih =>
    have pp := pr p (mem_insert_self _ _)
    have pos : 0 < 1-wt p := sub_pos.mpr (wt_lt p pp)
    let power := fun d : ℕ => d.factorization p
    let rest := fun d : ℕ => d / p^(power d)
    let split := fun d => (power d, rest d)
    let V := D.image rest
    let I := range (D.sup power + 1)
    have identity (d : ℕ) : p^(power d)*(rest d)=d := Nat.ordProj_mul_ordCompl_eq_self d p
    have sub : D.image split ⊆ I ×ˢ V := by
      intro x hx
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=power) hd)), mem_image_of_mem rest hd⟩
    have inj : Set.InjOn split (D : Set ℕ) := fun a _ b _ eq =>
      (identity a).symm.trans ((congrArg (fun v : ℕ × ℕ => p^v.1*v.2) eq).trans (identity b))
    have hg := geom_sum_mul_neg (wt p) (D.sup power+1)
    have geo : (∑ j ∈ I, (wt p)^j) ≤ (1-wt p)⁻¹ := by
      rw [← one_div, le_div_iff₀ pos]
      change (∑ j ∈ range (D.sup power+1), (wt p)^j)*(1-wt p) ≤ 1
      linarith only [hg,pow_nonneg (wt_nonneg p) (D.sup power+1)]
    have rem := ih (fun q h => pr q (mem_insert_of_mem h)) V (by
      intro v hv
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
      refine ⟨Nat.ordCompl_pos p (sup d hd).1.ne',?_⟩
      intro q qp qd
      have mem := (sup d hd).2 q qp (qd.trans (Nat.ordCompl_dvd d p))
      rcases mem_insert.mp mem with eq | mem
      · subst q
        exact (Nat.not_dvd_ordCompl pp (sup d hd).1.ne' qd).elim
      · exact mem)
    calc
      _ = ∑ x ∈ D.image split, (wt p)^x.1 * wt x.2 := by
        rw [sum_image inj]
        exact sum_congr rfl (fun d _ => (congrArg wt (identity d)).symm.trans (by rw [wt_mul,wt_pow]))
      _ ≤ ∑ x ∈ I ×ˢ V, (wt p)^x.1 * wt x.2 := sum_le_sum_of_subset_of_nonneg sub
        (fun x _ _ => mul_nonneg (pow_nonneg (wt_nonneg p) _) (wt_nonneg x.2))
      _ = (∑ j ∈ I,(wt p)^j)*(∑ v ∈ V,wt v) := by
        rw [sum_product,sum_mul]; simp_rw [mul_sum]
      _ ≤ (1-wt p)⁻¹*(∏ q ∈ P,(1-wt q)⁻¹) := mul_le_mul geo rem
        (sum_nonneg fun q _ => wt_nonneg q) (inv_nonneg.mpr pos.le)
      _ = _ := by rw [prod_insert hnot]

private theorem euler_pos (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S, (1-wt p)⁻¹ :=
  prod_pos (fun p h => inv_pos.mpr (sub_pos.mpr (wt_lt p (pr p h))))

private theorem binary_weight : (1-wt 2)⁻¹ < 4 := by
  have root : (4/3:ℝ) < Real.sqrt (2:ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have w : wt 2 < 3/4 := by
    change 1/Real.sqrt (2:ℝ) < 3/4
    rw [div_lt_iff₀ (by positivity)]
    linarith
  rw [← one_div,div_lt_iff₀ (sub_pos.mpr (wt_lt _ Nat.prime_two))]
  linarith

private theorem odd_weight {p : ℕ} (hp : 3≤p) : (1-wt p)⁻¹ ≤ 3 := by
  have h : (3:ℝ)≤p := by exact_mod_cast hp
  have root : (3/2:ℝ) < Real.sqrt (p:ℝ) := Real.lt_sqrt_of_sq_lt (by linarith)
  have w : wt p < 2/3 := by
    change 1/Real.sqrt (p:ℝ) < 2/3
    rw [div_lt_iff₀ (by linarith : 0<Real.sqrt (p:ℝ))]
    linarith
  rw [← one_div,div_le_iff₀ (by linarith : 0<1-wt p)]
  linarith

/-- A finite product over the actual repeated primes bounds the least simple prime. -/
private theorem least_from_roots (P R L : Finset ℕ) (sub : L ⊆ P)
    (pr : ∀ z ∈ R, z.Prime ∧ z≠2)
    (shape : ∀ q ∈ L, 3 ≤ q ∧ ∀ p, p.Prime → p ∣ q+1 → p=2 ∨ p∈R)
    (mass : (1/16:ℝ) ≤ ∑ q ∈ L, 2/((q:ℝ)-1)) :
    ∃ p ∈ P, (p:ℝ) ≤ (256*(∏ z ∈ R, (1-wt z)⁻¹))^2 := by
  classical
  let V := ∏ z ∈ R, (1-wt z)⁻¹
  let H := 256*V
  have vp : 0<V := euler_pos R (fun z h => (pr z h).1)
  have hp : 0<H := by dsimp [H]; positivity
  by_contra! none
  let D := L.image (fun q => q+1)
  have supp : ∀ d ∈ D, 0<d ∧ ∀ p, p.Prime → p∣d → p∈insert 2 R := by
    intro d hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    exact ⟨by omega,fun p pp hd => mem_insert.mpr ((shape q hq).2 p pp hd)⟩
  have pr2 : ∀ p ∈ insert 2 R, p.Prime := by
    intro p h
    rcases mem_insert.mp h with rfl | hh
    · exact Nat.prime_two
    · exact (pr p hh).1
  have bound := smooth_mass (insert 2 R) pr2 D supp
  have no2 : 2∉R := fun h => (pr 2 h).2 rfl
  rw [prod_insert no2] at bound
  have exactB : (∑ d ∈ D, wt d) < 4*V :=
    bound.trans_lt (mul_lt_mul_of_pos_right binary_weight vp)
  have per (q : ℕ) (h : q∈L) : 2/((q:ℝ)-1) ≤ (4/H)*wt (q+1) := by
    have qlo : (3:ℝ)≤q := by exact_mod_cast (shape q h).1
    have hq : H^2 < (q:ℝ) := none q (sub h)
    have root : H ≤ Real.sqrt ((q:ℝ)+1) := Real.le_sqrt_of_sq_le (by linarith)
    have sr : 0<Real.sqrt ((q:ℝ)+1) := by linarith
    have square := Real.sq_sqrt (by linarith : 0≤(q:ℝ)+1)
    calc
      _ ≤ 4/((q:ℝ)+1) := (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
      _ ≤ 4/(H*Real.sqrt ((q:ℝ)+1)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hp sr)
        nlinarith only [square,mul_le_mul_of_nonneg_right root sr.le]
      _ = _ := by simp [wt,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  have final : (∑ q ∈ L, 2/((q:ℝ)-1)) < (4/H)*(4*V) := calc
    _ ≤ ∑ q ∈ L, (4/H)*wt (q+1) := sum_le_sum per
    _ = (4/H)*(∑ d ∈ D, wt d) := by
      rw [mul_sum,show D=L.image (fun q => q+1) from rfl,sum_image]
      intro a _ b _ eq; change a+1=b+1 at eq; omega
    _ < _ := mul_lt_mul_of_pos_left exactB (by positivity)
  have hval : (4/H)*(4*V) = 1/16 := by dsimp only [H]; field_simp [ne_of_gt vp] <;> ring
  linarith only [mass, final, hval]

/-- The simple odd primes carry a definite share of the unitary divisor product.
Their successor chains end at integers supported on 2 and the repeated odd primes. -/
private theorem endpoint_mass (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    let O := n.primeFactors.erase 2
    let R := O.filter (fun p => 2≤n.factorization p)
    let P := O.filter (fun p => p∉R)
    ∃ L ⊆ P, (∀ q ∈ L, 3≤q ∧ ∀ p, p.Prime → p∣q+1 → p=2 ∨ p∈R) ∧
      (1/16:ℝ) ≤ ∑ q ∈ L, 2/((q:ℝ)-1) := by
  classical
  let O := n.primeFactors.erase 2
  let R := O.filter (fun p => 2≤n.factorization p)
  let P := O.filter (fun p => p∉R)
  let m := n.factorization 2
  let K := ∏ z ∈ R, z^n.factorization z
  let J := ∏ z ∈ R, (1+z^n.factorization z)
  have h2 := two_dvd_of_isUnitaryPerfect hn
  have hzO (z : ℕ) (h : z∈O) : z.Prime := Nat.prime_of_mem_primeFactors (mem_erase.mp h).2
  have rprime (z : ℕ) (h : z∈R) : z.Prime ∧ z≠2 :=
    ⟨hzO z (mem_filter.mp h).1,ne_of_mem_erase (mem_filter.mp h).1⟩
  have pprime (z : ℕ) (h : z∈P) : z.Prime ∧ z≠2 :=
    ⟨hzO z (mem_filter.mp h).1,ne_of_mem_erase (mem_filter.mp h).1⟩
  have two (z : ℕ) (h : z∈R) : 2≤n.factorization z := (mem_filter.mp h).2
  have simple (z : ℕ) (h : z∈n.primeFactors) (h2' : z≠2) (hr : z∉R) : n.factorization z=1 := by
    have pos := (Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors h)
    have small : ¬2≤n.factorization z := fun hh => hr (mem_filter.mpr ⟨mem_erase.mpr ⟨h2',h⟩,hh⟩)
    omega
  have hfilter : O.filter (fun z => z∈R) = R := by
    ext z
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
  have E := kernel_balance (N:=R) hn h2 simple
  change (2^m+1)*(∏ z ∈ O.filter (fun z => z∈R), (1+z^n.factorization z))*(∏ q ∈ P, (q+1)) =
    2^(m+1)*(∏ z ∈ O.filter (fun z => z∈R),z^n.factorization z)*∏ q ∈ P,q at E
  rw [hfilter] at E
  change (2^m+1)*J*(∏ q ∈ P, (q+1)) = 2^(m+1)*K*∏ q ∈ P,q at E
  have core : ∀ c : ℕ, c.Prime → c∣K → c∈R := by
    intro c pr hd
    obtain ⟨z,hz,hdz⟩ := (pr.prime.dvd_finsetProd_iff _).mp hd
    exact ((Nat.prime_dvd_prime_iff_eq pr (rprime z hz).1).mp (pr.dvd_of_dvd_pow hdz)).symm ▸ hz
  obtain ⟨close,_,once,_⟩ := facts pprime core E
  obtain ⟨g,edge,inj,tip⟩ := graph pprime (fun c hc => once c (pprime c hc).1 (pprime c hc).2 (mem_filter.mp hc).2)
  let L := P.filter (fun p => g p ∉ P)
  have sub : L ⊆ P := filter_subset ..
  refine ⟨L,sub,?_,?_⟩
  · intro q hq
    have pr := pprime q (sub hq)
    have lower := pr.1.two_le
    have ne2 := pr.2
    refine ⟨by omega,?_⟩
    intro p pp pd
    by_contra! nope
    have forced := close p pp nope.1 nope.2 q (sub hq) pd
    exact (tip q (sub hq)).mp (mem_filter.mp hq).2 p forced pd
  · have edgeMass := path g (fun p h => (pprime p h).1.two_le)
      (fun q h hg => two_mul_le (pprime _ hg).1 (pprime _ hg).2 (pprime q h).1 (pprime q h).2 (edge q h hg).1) inj
    refine le_trans ?_ edgeMass
    let u (p : ℕ) := 1+1/(p:ℝ)
    let f (p : ℕ) := 1/((p:ℝ)+1)
    let A := ∏ p ∈ P, u p
    let B := ∏ p ∈ P, (1-f p)
    have hpK : 0<K := prod_pos (fun z hz => pow_pos (rprime z hz).1.pos _)
    have eq := balance_real pprime hpK E
    change (1+1/(2:ℝ)^m)*((J:ℝ)/K)*A=2 at eq
    have invs : A*B=1 := by
      dsimp only [A,B]
      rw [←prod_mul_distrib]
      apply prod_eq_one
      intro p h
      have pos : (0:ℝ)<p := by exact_mod_cast (pprime p h).1.pos
      have pos' : (0:ℝ)<(p:ℝ)+1 := by linarith
      dsimp [u,f]
      field_simp <;> ring
    have recover : 2*B=(1+1/(2:ℝ)^m)*((J:ℝ)/K) := calc
      _ = ((1+1/(2:ℝ)^m)*((J:ℝ)/K)*A)*B := by rw [eq]
      _ = _ := by rw [mul_assoc ((1+1/(2:ℝ)^m)*((J:ℝ)/K)),invs,mul_one]
    have capQ := square_budget R rprime
    have cap : (∏ p ∈ R, (1+1/(p:ℝ)^2)) ≤ 5/4 := by exact_mod_cast capQ
    have ratio : (J:ℝ)/K ≤ 5/4 := calc
      _ = ∏ z ∈ R, (1+1/(z:ℝ)^(n.factorization z)) := by
        dsimp only [J,K]
        push_cast
        rw [← Finset.prod_div_distrib]
        apply prod_congr rfl
        intro z hz
        have zp : (0:ℝ)<z := by exact_mod_cast (rprime z hz).1.pos
        field_simp <;> ring
      _ ≤ ∏ z ∈ R, (1+1/(z:ℝ)^2) := by
        apply prod_le_prod (fun z _ => by positivity)
        intro z hz
        have z1 : (1:ℝ)≤z := by exact_mod_cast (rprime z hz).1.one_le
        have zp2 : (0:ℝ)<(z:ℝ)^2 := pow_pos (by linarith) _
        linarith only [one_div_le_one_div_of_le zp2 (pow_le_pow_right₀ z1 (two z hz))]
      _ ≤ _ := cap
    have mp : 0 < m := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' h2
    have pow2 : (2:ℝ) ≤ 2^m := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤m by omega))
    have coeff : 1+1/(2:ℝ)^m ≤ 3/2 := by
      linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) pow2]
    have high := mul_le_mul coeff ratio (by positivity : 0≤(J:ℝ)/K) (by norm_num : (0:ℝ)≤3/2)
    have lost := product_loss P f (fun p _ => by
      change 0≤1/((p:ℝ)+1) ∧ 1/((p:ℝ)+1)≤1
      exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith [show (0:ℝ)≤p by positivity])⟩)
    change 1-B ≤ ∑ p ∈ P,1/((p:ℝ)+1) at lost
    linarith only [high,recover,lost]

private theorem prime_alternatives (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    let O := n.primeFactors.erase 2
    let R := O.filter (fun p => 2≤n.factorization p)
    let P := O.filter (fun p => p∉R)
    (∃ p ∈ P, p≤262144) ∨
      ((∃ p ∈ P, p≤(256*3^R.card)^2) ∧ (∃ z ∈ R, z<4*R.card^2)) := by
  classical
  let O := n.primeFactors.erase 2
  let R := O.filter (fun p => 2≤n.factorization p)
  let P := O.filter (fun p => p∉R)
  let V := ∏ z ∈ R, (1-wt z)⁻¹
  change (∃ p ∈ P, p≤262144) ∨ _
  have pr (z : ℕ) (h : z∈R) : z.Prime ∧ z≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp h).1),
      ne_of_mem_erase (mem_filter.mp h).1⟩
  obtain ⟨L,sub,shape,mass⟩ := endpoint_mass n hn
  obtain ⟨p,hp,ple⟩ := least_from_roots P R L sub pr shape mass
  have vp : 0<V := euler_pos R (fun z h => (pr z h).1)
  have consequence (C : ℕ) (vc : V≤C) : p≤(256*C)^2 := by
    have hh : (256:ℝ)*V ≤ 256*C := mul_le_mul_of_nonneg_left vc (by norm_num)
    have final := ple.trans (pow_le_pow_left₀ (by positivity : (0:ℝ)≤256*V) hh 2)
    exact_mod_cast final
  by_cases thin : (∑ z ∈ R, wt z) ≤ 1/2
  · have loss := product_loss R wt (fun z h => ⟨wt_nonneg z,(wt_lt z (pr z h).1).le⟩)
    have half : (1/2:ℝ) ≤ ∏ z ∈ R, (1-wt z) := by linarith
    have pos : 0 < ∏ z ∈ R, (1-wt z) := by linarith
    have vc : V ≤ 2 := by
      dsimp only [V]
      rw [prod_inv_distrib,← one_div,div_le_iff₀ pos]
      linarith
    exact Or.inl ⟨p,hp,consequence 2 (by simpa using vc)⟩
  · right
    have vc : V ≤ (3:ℝ)^R.card := calc
      _ ≤ ∏ _z ∈ R, (3:ℝ) := by
        apply prod_le_prod (fun z hz => (inv_pos.mpr (sub_pos.mpr (wt_lt z (pr z hz).1))).le)
        intro z hz
        have hp2 := (pr z hz).1.two_le
        have hne := (pr z hz).2
        exact odd_weight (by omega)
      _ = _ := by simp
    refine ⟨⟨p,hp,consequence (3^R.card) (by exact_mod_cast vc)⟩,?_⟩
    by_contra! no
    have rc : 0<R.card := by
      by_contra! h
      have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
      simp [empty] at thin
    have rpos : (0:ℝ)<R.card := by exact_mod_cast rc
    have per (z : ℕ) (hz : z∈R) : wt z ≤ 1/(2*(R.card:ℝ)) := by
      have cast : (4:ℝ)*(R.card:ℝ)^2 ≤ z := by exact_mod_cast no z hz
      have root : 2*(R.card:ℝ) ≤ Real.sqrt (z:ℝ) := Real.le_sqrt_of_sq_le (by nlinarith only [cast])
      exact one_div_le_one_div_of_le (by positivity) root
    apply thin
    calc
      _ ≤ ∑ _z ∈ R, 1/(2*(R.card:ℝ)) := sum_le_sum per
      _ = 1/2 := by simp only [sum_const,nsmul_eq_mul]; field_simp

/-- Bound the exponent of two when a small odd prime occurs once. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    let O := n.primeFactors.erase 2
    let R := O.filter (fun p => 2≤n.factorization p)
    let P := O.filter (fun p => p∉R)
    (∃ p ∈ P, p≤262144) → padicValNat 2 n ≤ A

/-- Bound the exponent when both a bounded simple prime and a small repeated prime are forced. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    let O := n.primeFactors.erase 2
    let R := O.filter (fun p => 2≤n.factorization p)
    let P := O.filter (fun p => p∉R)
    (∀ p ∈ P, 262144<p) → (∃ p ∈ P, p≤(256*3^R.card)^2) →
    (∃ z ∈ R, z<4*R.card^2) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2.H2 := by
  classical
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨max A B,?_⟩
  intro n hn hc
  let O := n.primeFactors.erase 2
  let R := O.filter (fun p => 2≤n.factorization p)
  let P := O.filter (fun p => p∉R)
  by_cases h : ∃ p ∈ P, p≤262144
  · exact (ha n hn hc h).trans (le_max_left _ _)
  obtain ⟨sp,rp⟩ := (prime_alternatives n hn).resolve_left h
  push_neg at h
  exact (hb n hn hc h sp rp).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R4
