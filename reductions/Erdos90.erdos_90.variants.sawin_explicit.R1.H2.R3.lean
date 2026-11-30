import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1
import Mathlib

/-!
# A uniform finite witness for Sawin's arithmetic step

Credit: @Katsurado

In Lemma 11 of https://arxiv.org/abs/2605.20579 take the first 29 odd
primes for T and the first 80 primes congruent to 1 modulo 4 after 113
for S. Charging two Frobenius conditions for every member of S gives
190 ≤ 196. All auxiliary primes are unramified and already split in
the Gaussian field. An inertia degree at most two suffices. Take k = 3
at every auxiliary prime and R = 2.

The first input isolates the totally real tower in this class of prime
sets. The second is the quadratic transfer for adjoining i used in R2.
The finite checks and the inequality for the exponent are proved below.
-/

namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H2_R3

open Real Finset NumberField

/-- Sawin's totally real tower with a conservative bound on the number
of Frobenius conditions. B bounds the root discriminant of its base. -/
def H1 : Prop :=
  ∀ (T S : Finset ℕ) (B : ℕ),
    (∀ q ∈ T, q.Prime ∧ q % 2 = 1) →
    (T.filter (fun q => q % 4 = 3)).card % 2 = 1 →
    (∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ p ∉ T) →
    4 * (T.card + 2 * S.card + 1) ≤ (T.card - 1)^2 →
    4 * (∏ q ∈ T, q) ≤ B^2 →
    ∀ N : ℕ, ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : NumberField F)
        (_ : IsTotallyReal F),
      N ≤ Module.finrank ℚ F ∧ |(NumberField.discr F : ℝ)| ≤ (B : ℝ)^Module.finrank ℚ F ∧
      ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
        P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ ≤ 2

/-- The relative discriminant bound and splitting at the primes that
are already split in the Gaussian field. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [NumberField F] [IsTotallyReal F],
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : NumberField K) (_ : IsTotallyComplex K)
        (_ : Algebra F K) (_ : Algebra.IsQuadraticExtension F K),
      |(NumberField.discr K : ℝ)| / |(NumberField.discr F : ℝ)| ≤
        (4 : ℝ) ^ Module.finrank ℚ F * |(NumberField.discr F : ℝ)| ∧
      ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
        Nat.card (P.primesOver (𝓞 K)) = 2

lemma finite_product_bound (S : Finset ℕ) (hS : (∏ p ∈ S, p) ≤ 2^730) :
    (∏ p ∈ S, (p : ℝ) ^ (3/2 : ℝ)) ≤ (2 : ℝ)^1095 := by
  have hcast : (∏ p ∈ S, (p : ℝ)) ≤ (2 : ℝ)^730 := by
    have hc : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ ((2 ^ 730 : ℕ) : ℝ) := Nat.cast_le.mpr hS
    simpa only [Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat] using hc
  have square (p : ℕ) : ((p : ℝ)^(3/2 : ℝ))^2 = (p : ℝ)^3 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    rw [show (3/2 : ℝ)*(↑(2:ℕ):ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  calc
    _ = ∏ p ∈ S, ((p : ℝ)^(3/2 : ℝ))^2 := (Finset.prod_pow S 2 _).symm
    _ = ∏ p ∈ S, (p : ℝ)^3 := Finset.prod_congr rfl (fun p _ => square p)
    _ = (∏ p ∈ S, (p : ℝ))^3 := Finset.prod_pow S 3 _
    _ ≤ ((2 : ℝ)^730)^3 := pow_le_pow_left₀ (Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)) hcast _
    _ = ((2 : ℝ)^1095)^2 :=
      (pow_mul (2 : ℝ) 730 3).symm.trans (pow_mul (2 : ℝ) 1095 2)

lemma exponent_bound (S : Finset ℕ) (hc : S.card = 80)
    (hS : (∏ p ∈ S, p) ≤ 2^730) :
    (2*2*(∏ p ∈ S, (p : ℝ)^((3:ℝ)/(2*1)))+1)^(0.014114:ℝ) <
      (1-1/2)*sqrt (2*Real.pi/exp 1)*(∏ _p ∈ S, ((3:ℝ)+1)^((1:ℝ)/(2*1*2))) /
        (((2:ℝ)^80)^(1/4:ℝ) * sqrt (log ((2:ℝ)^80))) := by
  have hprod := finite_product_bound S hS
  have hb : 2*2*(∏ p ∈ S, (p : ℝ)^((3:ℝ)/(2*1)))+1 ≤ (2:ℝ)^1098 := by
    simp only [mul_one]
    calc
      _ ≤ 2*2*(2:ℝ)^1095+1 := by linarith only [hprod]
      _ ≤ _ := by
        rw [show (1098 : ℕ) = 1095 + 3 by decide, pow_add (2 : ℝ) 1095 3,
          show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num]
        set B : ℝ := 2 ^ (1095 : ℕ)
        have hB : 1 ≤ B := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have bound (x : ℝ) (hx : 1 ≤ x) : 2 * 2 * x + 1 ≤ x * 8 := calc
          2 * 2 * x + 1 ≤ 2 * 2 * x + x := add_le_add le_rfl hx
          _ = 5 * x := by ring
          _ ≤ 8 * x := mul_le_mul_of_nonneg_right (by norm_num)
            ((by norm_num : (0 : ℝ) ≤ 1).trans hx)
          _ = x * 8 := mul_comm _ _
        exact bound B hB
  have hl : (2*2*(∏ p ∈ S, (p : ℝ)^((3:ℝ)/(2*1)))+1)^(0.014114:ℝ) < (2:ℝ)^16 := calc
    _ ≤ ((2:ℝ)^1098)^(0.014114:ℝ) := Real.rpow_le_rpow (by positivity) hb (by norm_num)
    _ = (2:ℝ)^((1098:ℝ)*0.014114) := (Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2) 1098 _).symm
    _ < (2:ℝ)^(16:ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    _ = (2:ℝ)^(16:ℕ) := Real.rpow_natCast _ _
  have hdir : (∏ _p ∈ S, ((3:ℝ)+1)^((1:ℝ)/(2*1*2))) = (2:ℝ)^40 := by
    rw [Finset.prod_const, hc, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3+1)]
    norm_num
  have hroot : ((2:ℝ)^80)^(1/4:ℝ) = (2:ℝ)^20 := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
    norm_num
  have hlog : log ((2:ℝ)^80) ≤ 64 := by
    rw [Real.log_pow]
    simp only [Nat.cast_ofNat]
    calc
      (80 : ℝ) * log 2 ≤ 80 * 0.6931471808 :=
        mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by norm_num)
      _ ≤ 64 := by norm_num
  have hsqrt : sqrt (log ((2:ℝ)^80)) ≤ 8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hpi : 1 ≤ sqrt (2*Real.pi/exp 1) := by
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ (exp_pos _)).2
    norm_num only [one_pow, one_mul]
    linarith only [Real.pi_gt_d6, Real.exp_one_lt_d9]
  apply hl.trans_le
  rw [hdir,hroot]
  apply (le_div_iff₀ (mul_pos (by positivity) (sqrt_pos.2 (log_pos (by norm_num))))).2
  calc
    _ ≤ (2:ℝ)^16 * (2^20 * 8) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt (by positivity)) (by positivity)
    _ = (1-1/2)*(1:ℝ)*2^40 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi (by norm_num)) (by positivity)

private def tList : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
private def s0 : List ℕ := [137, 149, 157, 173, 181, 193, 197, 229, 233, 241]
private def s1 : List ℕ := [257, 269, 277, 281, 293, 313, 317, 337, 349, 353]
private def s2 : List ℕ := [373, 389, 397, 401, 409, 421, 433, 449, 457, 461]
private def s3 : List ℕ := [509, 521, 541, 557, 569, 577, 593, 601, 613, 617]
private def s4 : List ℕ := [641, 653, 661, 673, 677, 701, 709, 733, 757, 761]
private def s5 : List ℕ := [769, 773, 797, 809, 821, 829, 853, 857, 877, 881]
private def s6 : List ℕ := [929, 937, 941, 953, 977, 997, 1009, 1013, 1021, 1033]
private def s7 : List ℕ := [1049, 1061, 1069, 1093, 1097, 1109, 1117, 1129, 1153, 1181]
private def sList : List ℕ := s0 ++ (s1 ++ (s2 ++ (s3 ++ (s4 ++ (s5 ++ (s6 ++ (s7)))))))
private def T : Finset ℕ := tList.toFinset
private def S : Finset ℕ := sList.toFinset


set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
private theorem tNodup : tList.Nodup := by dsimp only [tList]; decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
private theorem sNodup : sList.Nodup := by dsimp only [sList, s0, s1, s2, s3, s4, s5, s6, s7]; decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
private theorem tListFactsList (q : ℕ) (h : q ∈ tList) : q.Prime ∧ q % 2 = 1 ∧ q ≤ 113 := by
  simp only [tList, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem tFacts (q : ℕ) (h : q ∈ T) : q.Prime ∧ q % 2 = 1 ∧ q ≤ 113 :=
  tListFactsList q (List.mem_toFinset.mp h)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
private theorem s0FactsList (p : ℕ) (h : p ∈ s0) : p.Prime ∧ p % 4 = 1 ∧ 113 < p := by
  simp only [s0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
private theorem s1FactsList (p : ℕ) (h : p ∈ s1) : p.Prime ∧ p % 4 = 1 ∧ 113 < p := by
  simp only [s1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
private theorem s2FactsList (p : ℕ) (h : p ∈ s2) : p.Prime ∧ p % 4 = 1 ∧ 113 < p := by
  simp only [s2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
private theorem s3FactsList (p : ℕ) (h : p ∈ s3) : p.Prime ∧ p % 4 = 1 ∧ 113 < p := by
  simp only [s3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
private theorem s4FactsList (p : ℕ) (h : p ∈ s4) : p.Prime ∧ p % 4 = 1 ∧ 113 < p := by
  simp only [s4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
private theorem s5FactsList (p : ℕ) (h : p ∈ s5) : p.Prime ∧ p % 4 = 1 ∧ 113 < p := by
  simp only [s5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
private theorem s6FactsList (p : ℕ) (h : p ∈ s6) : p.Prime ∧ p % 4 = 1 ∧ 113 < p := by
  simp only [s6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
private theorem s7FactsList (p : ℕ) (h : p ∈ s7) : p.Prime ∧ p % 4 = 1 ∧ 113 < p := by
  simp only [s7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem sFacts (p : ℕ) (h : p ∈ S) : p.Prime ∧ p % 4 = 1 ∧ 113 < p := by
  have hList : p ∈ sList := List.mem_toFinset.mp h
  simp only [sList, List.mem_append] at hList
  rcases hList with h | h | h | h | h | h | h | h
  · exact s0FactsList p h
  · exact s1FactsList p h
  · exact s2FactsList p h
  · exact s3FactsList p h
  · exact s4FactsList p h
  · exact s5FactsList p h
  · exact s6FactsList p h
  · exact s7FactsList p h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
private theorem ht : ∀ q ∈ T, q.Prime ∧ q % 2 = 1 := fun q h => ⟨(tFacts q h).1, (tFacts q h).2.1⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
private theorem hp : ∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ p ∉ T := by
  intro p hs
  obtain ⟨hpr, hmod, hlo⟩ := sFacts p hs
  exact ⟨hpr, hmod, fun hT => (Nat.not_lt_of_ge (tFacts p hT).2.2) hlo⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
private theorem hodd : (T.filter (fun q => q % 4 = 3)).card % 2 = 1 := by
  dsimp only [T, tList]
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
private theorem hTcard : T.card = 29 := (List.toFinset_card_of_nodup tNodup).trans (by rfl)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
private theorem hc : S.card = 80 := (List.toFinset_card_of_nodup sNodup).trans (by rfl)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
private theorem hgs : 4 * (T.card + 2 * S.card + 1) ≤ (T.card - 1)^2 := by
  rw [hTcard, hc]
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
private theorem hdisc : 4 * (∏ q ∈ T, q) ≤ ((2 : ℕ)^78)^2 := by
  change 4 * tList.toFinset.prod (fun q : ℕ => q) ≤ _
  rw [List.prod_toFinset (fun q : ℕ => q) tNodup]
  dsimp only [tList]
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
private theorem hprod : (∏ p ∈ S, p) ≤ 2^730 := by
  change sList.toFinset.prod (fun p : ℕ => p) ≤ _
  rw [List.prod_toFinset (fun p : ℕ => p) sNodup]
  dsimp only [sList, s0, s1, s2, s3, s4, s5, s6, s7]
  decide

theorem main : H1 → H2 → OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1.H2 := by
  intro tower transfer
  refine ⟨S,fun _ => 1,fun _ => 2,fun _ => 3,(2:ℝ)^80,2,by norm_num,by norm_num,
    fun p h => ⟨(hp p h).1,by norm_num,by norm_num,by norm_num⟩,by simpa only [Nat.cast_ofNat, Nat.cast_one] using exponent_bound S hc hprod,?_⟩
  intro N
  obtain ⟨F,ff,fc,fn,fr,hd,hD,localF⟩ := tower T S (2^78) ht hodd hp hgs hdisc N
  letI := ff
  letI := fc
  letI := fn
  letI := fr
  obtain ⟨K,kf,kc,kn,kr,ak,qk,dr,split⟩ := transfer F
  refine ⟨F,K,ff,fc,fn,fr,kf,kc,kn,kr,ak,qk,hd,dr.trans ?_,?_⟩
  · calc
      _ ≤ (4:ℝ)^Module.finrank ℚ F * (↑((2:ℕ)^78):ℝ)^Module.finrank ℚ F :=
        mul_le_mul_of_nonneg_left hD (by positivity)
      _ = ((2:ℝ)^80)^Module.finrank ℚ F := by rw [← mul_pow]; norm_num
  · intro p h P hP
    obtain ⟨he,hf⟩ := localF p h P hP
    exact ⟨he,hf,split p (hp p h).1 (hp p h).2.1 P hP⟩

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H2_R3
