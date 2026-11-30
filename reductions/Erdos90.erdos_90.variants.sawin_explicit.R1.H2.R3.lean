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
  have hcast : (∏ p ∈ S, (p : ℝ)) ≤ (2 : ℝ)^730 := by exact_mod_cast hS
  have square (p : ℕ) : ((p : ℝ)^(3/2 : ℝ))^2 = (p : ℝ)^3 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    rw [show (3/2 : ℝ)*(↑(2:ℕ):ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  calc
    _ = ∏ p ∈ S, ((p : ℝ)^(3/2 : ℝ))^2 := (Finset.prod_pow S 2 _).symm
    _ = ∏ p ∈ S, (p : ℝ)^3 := Finset.prod_congr rfl (fun p _ => square p)
    _ = (∏ p ∈ S, (p : ℝ))^3 := Finset.prod_pow S 3 _
    _ ≤ ((2 : ℝ)^730)^3 := pow_le_pow_left₀ (Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)) hcast _
    _ = ((2 : ℝ)^1095)^2 := by norm_num

lemma exponent_bound (S : Finset ℕ) (hc : S.card = 80)
    (hS : (∏ p ∈ S, p) ≤ 2^730) :
    (2*2*(∏ p ∈ S, (p : ℝ)^((3:ℝ)/(2*1)))+1)^(0.014114:ℝ) <
      (1-1/2)*sqrt (2*pi/exp 1)*(∏ _p ∈ S, ((3:ℝ)+1)^((1:ℝ)/(2*1*2))) /
        (((2:ℝ)^80)^(1/4:ℝ) * sqrt (log ((2:ℝ)^80))) := by
  have hprod := finite_product_bound S hS
  have hb : 2*2*(∏ p ∈ S, (p : ℝ)^((3:ℝ)/(2*1)))+1 ≤ (2:ℝ)^1098 := by
    simp only [mul_one]
    calc
      _ ≤ 2*2*(2:ℝ)^1095+1 := by linarith only [hprod]
      _ ≤ _ := by norm_num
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
    linarith [Real.log_two_lt_d9]
  have hsqrt : sqrt (log ((2:ℝ)^80)) ≤ 8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hpi : 1 ≤ sqrt (2*pi/exp 1) := by
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ (exp_pos _)).2
    linarith [Real.pi_gt_d6, Real.exp_one_lt_d9]
  apply hl.trans_le
  rw [hdir,hroot]
  apply (le_div_iff₀ (mul_pos (by positivity) (sqrt_pos.2 (log_pos (by norm_num))))).2
  calc
    _ ≤ (2:ℝ)^16 * (2^20 * 8) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt (by positivity)) (by positivity)
    _ = (1-1/2)*(1:ℝ)*2^40 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi (by norm_num)) (by positivity)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1.H2 := by
  intro tower transfer
  let T := (Finset.Icc 3 113).filter Nat.Prime
  let S := (Finset.Icc 114 1181).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1)
  have facts :
      (∀ q ∈ T, q.Prime ∧ q % 2 = 1) ∧
      (T.filter (fun q => q % 4 = 3)).card % 2 = 1 ∧
      4 * (T.card + 2 * S.card + 1) ≤ (T.card - 1)^2 ∧
      4 * (∏ q ∈ T, q) ≤ ((2:ℕ)^78)^2 ∧ S.card = 80 ∧ (∏ p ∈ S, p) ≤ 2^730 := by
    dsimp only [T, S]
    decide
  obtain ⟨ht, hodd, hgs, hdisc, hc, hprod⟩ := facts
  have hp : ∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ p ∉ T := by
    intro p h
    obtain ⟨hint, hpr, hmod⟩ := Finset.mem_filter.mp h
    refine ⟨hpr,hmod,?_⟩
    intro hT
    have hhi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hT).1).2
    have hlo := (Finset.mem_Icc.mp hint).1
    omega
  refine ⟨S,fun _ => 1,fun _ => 2,fun _ => 3,(2:ℝ)^80,2,by norm_num,by norm_num,
    fun p h => ⟨(hp p h).1,by decide,by decide,by decide⟩,exponent_bound S hc hprod,?_⟩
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
