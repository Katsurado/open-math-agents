import OMAReductions.R_oeis_a006093_R1_H1_R1

/-!
The sum over any finite right block is strictly below a telescoping bound
for the whole remaining tail. The first term on the left then bounds
the exponent and the right starting prime independently of the right
endpoint. This also rules out both of the first two left starting primes.
-/
open Finset OMA.S_oeis_a006093

namespace OMA.R_oeis_a006093_R1_H1_R1_H2_R1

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

private lemma intervalSum_eq_sum (m i j : ℕ) :
    intervalSum (-1) m i j =
      ∑ k ∈ Icc i j, (1 : ℚ) / ((Nat.nth Nat.Prime (k-1)-1 : ℕ) : ℚ)^m := by
  unfold intervalSum
  apply sum_congr rfl
  intro k _
  have h : 1 ≤ Nat.nth Nat.Prime (k-1) := by have := base_pos k; omega
  rw [Nat.cast_sub h]
  simp [sub_eq_add_neg]

private theorem step_difference {y z g : ℚ} {k : ℕ} (hy : 0 < y)
    (hg : 0 < g) (hk : 0 < k) (gap : y+g ≤ z) :
    g * (k:ℚ) * (1/z^(k+1)) < 1/y^k - 1/z^k := by
  have hyz : y < z := by linarith
  have hz := hy.trans hyz
  have kpos : 0 < (k:ℚ) := by exact_mod_cast hk
  have hdiv : g/z < (z-y)/y := calc
    g/z < g/y := div_lt_div_of_pos_left hg hy hyz
    _ ≤ (z-y)/y := (div_le_div_iff_of_pos_right hy).mpr (by linarith)
  have hnn : 0 ≤ (z-y)/y := div_nonneg (sub_nonneg.mpr hyz.le) hy.le
  have bern := one_add_mul_le_pow (show (-2:ℚ) ≤ (z-y)/y by linarith) k
  rw [show 1+(z-y)/y = z/y by field_simp; ring,div_pow] at bern
  have hsmall : (k:ℚ)*(g/z) < z^k/y^k-1 := by
    linarith only [mul_lt_mul_of_pos_left hdiv kpos,bern]
  calc
    g * (k:ℚ) * (1/z^(k+1)) = ((k:ℚ)*(g/z))/z^k := by rw [pow_succ]; ring
    _ < (z^k/y^k-1)/z^k := (div_lt_div_iff_of_pos_right (pow_pos hz _)).mpr hsmall
    _ = 1/y^k-1/z^k := by field_simp [hy.ne',hz.ne']; ring

private theorem tail_bound {w : ℕ → ℚ} {s t k : ℕ} {z g : ℚ}
    (hz : 0 < z) (hg : 0 < g) (hk : 0 < k) (hs : s ≤ t)
    (pos : ∀ l, 0 < w l) (first : z+g ≤ w s)
    (step : ∀ l, s ≤ l → w l + g ≤ w (l+1)) :
    g * (k:ℚ) * (∑ l ∈ Icc s t, 1/(w l)^(k+1)) < 1/z^k := by
  have telescope : g * (k:ℚ) * (∑ l ∈ Icc s t, 1/(w l)^(k+1)) ≤
      1/z^k - 1/(w t)^k := by
    induction t,hs using Nat.le_induction with
    | base => simpa using (step_difference hz hg hk first).le
    | succ t ht ih =>
      rw [sum_Icc_succ_top (by omega : s ≤ t+1),mul_add]
      have hnext := step_difference (pos t) hg hk (step t ht)
      linarith only [ih,hnext]
  have ht : 0 < 1/(w t)^k := one_div_pos.mpr (pow_pos (pos t) _)
  linarith only [telescope,ht]

private theorem tail_cutoff {w : ℕ → ℕ} {s t m x z g : ℕ}
    (hx : 0 < x) (hz : 0 < z) (hg : 0 < g) (hm : 2 ≤ m) (hs : s ≤ t)
    (pos : ∀ l, 0 < w l) (first : z+g ≤ w s)
    (step : ∀ l, s ≤ l → w l + g ≤ w (l+1))
    (sumlo : 1/(x:ℚ)^m ≤ ∑ l ∈ Icc s t, 1/(w l:ℚ)^m) :
    g*(m-1)*z^(m-1) < x^m := by
  let k := m-1
  have hk : 0 < k := by dsimp [k]; omega
  have hmk : m=k+1 := by dsimp [k]; omega
  have bound := tail_bound (w:=fun l => (w l:ℚ)) (z:=(z:ℚ)) (g:=(g:ℚ)) (k:=k)
    (by exact_mod_cast hz) (by exact_mod_cast hg) hk hs
    (fun l => by exact_mod_cast pos l) (by exact_mod_cast first)
    (fun l hl => by exact_mod_cast step l hl)
  rw [← hmk] at bound
  have weighted := (mul_le_mul_of_nonneg_left sumlo (by positivity : 0 ≤ (g:ℚ)*(k:ℚ))).trans_lt bound
  have xq : 0 < (x:ℚ) := by exact_mod_cast hx
  have zq : 0 < (z:ℚ) := by exact_mod_cast hz
  rw [mul_one_div,div_lt_div_iff₀ (pow_pos xq _) (pow_pos zq _),one_mul] at weighted
  exact_mod_cast weighted

private theorem prime_spacing {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    (Nat.nth Nat.Prime (a-1)-1)+2 ≤ Nat.nth Nat.Prime (b-1)-1 := by
  have va := Nat.add_two_le_nth_prime (a-1)
  have vb := Nat.add_two_le_nth_prime (b-1)
  have oa : Nat.nth Nat.Prime (a-1)%2=1 :=
    (Nat.prime_nth_prime _).eq_two_or_odd.resolve_left (by omega)
  have ob : Nat.nth Nat.Prime (b-1)%2=1 :=
    (Nat.prime_nth_prime _).eq_two_or_odd.resolve_left (by omega)
  have lt := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show a-1<b-1 by omega)
  omega

def H1 : Prop :=
  ∀ i j s t : ℕ, 3 ≤ i → i ≤ j → j < s → s ≤ t →
    let a (k : ℕ) := Nat.nth Nat.Prime (k-1)-1
    (∀ k ∈ Icc i j ∪ Icc s t, a k ∣ ((Icc i j ∪ Icc s t).erase k).lcm a) →
    a s ^ 2 ≤ (t+1-s)*a i ^ 2 →
    (j+1-i)*a s ^ 2 ≤ (t+1-s)*a j ^ 2 →
    2*(a s-2) < (a i)^2 →
    intervalSum (-1) 2 i j ≠ intervalSum (-1) 2 s t

def H2 : Prop :=
  ∀ m i j s t : ℕ, 3 ≤ m → 3 ≤ i → i ≤ j → j < s → s ≤ t →
    let a (k : ℕ) := Nat.nth Nat.Prime (k-1)-1
    (∀ k ∈ Icc i j ∪ Icc s t, a k ∣ ((Icc i j ∪ Icc s t).erase k).lcm a) →
    a s ^ m ≤ (t+1-s)*a i ^ m →
    (j+1-i)*a s ^ m ≤ (t+1-s)*a j ^ m →
    2*(m-1) < a i →
    2*(m-1)*(a s-2)^(m-1) < (a i)^m →
    intervalSum (-1) m i j ≠ intervalSum (-1) m s t

theorem main : H1 → H2 → OMA.R_oeis_a006093_R1_H1_R1.H2 := by
  classical
  intro square higher m i j s t hm hi hij hjs hst a support end1 end2 eq
  have pos (l : ℕ) : 0 < a l := base_pos l
  have sumlo : 1/(a i:ℚ)^m ≤ ∑ l ∈ Icc s t, 1/(a l:ℚ)^m := by
    rw [intervalSum_eq_sum,intervalSum_eq_sum] at eq
    change (∑ l ∈ Icc i j, 1/(a l:ℚ)^m) = ∑ l ∈ Icc s t, 1/(a l:ℚ)^m at eq
    rw [← eq]
    exact single_le_sum (fun l _ => by positivity) (left_mem_Icc.mpr hij)
  have il : i < s := hij.trans_lt hjs
  have pair : 2 ≤ i := by
    by_contra! small
    have h : i=1 := by omega
    have ai : a i=1 := by simp [a,h,Nat.nth_prime_zero_eq_two]
    have cutoff := tail_cutoff (g:=1) (x:=a i) (z:=a i) (pos i) (pos i) (by decide) hm hst
      pos (base_strict hi il) (fun l hl => base_strict (by omega) (Nat.lt_succ_self l)) sumlo
    simp [ai] at cutoff
    omega
  have gap : a i+2 ≤ a s := prime_spacing pair il
  have gaps (l : ℕ) (hl : s ≤ l) : a l+2 ≤ a (l+1) :=
    prime_spacing (by omega) (Nat.lt_succ_self l)
  have cutoff := tail_cutoff (g:=2) (x:=a i) (z:=a i) (pos i) (pos i) (by decide) hm hst
    pos gap gaps sumlo
  have pd : a i^m = a i * a i^(m-1) := by
    conv_lhs => rw [show m=(m-1)+1 by omega,pow_succ,mul_comm]
  rw [pd] at cutoff
  have ex := (Nat.mul_lt_mul_right (pow_pos (pos i) (m-1))).mp cutoff
  have large : 3 ≤ i := by
    by_contra! h
    have ii : i=2 := by omega
    have ai : a i=2 := by simp [a,ii,Nat.nth_prime_one_eq_three]
    rw [ai] at ex
    omega
  have zpos : 0 < a s-2 := by have := pos i; omega
  have zp : a s-2+2 ≤ a s := by omega
  have bound := tail_cutoff (g:=2) (x:=a i) (z:=a s-2) (pos i) zpos (by decide) hm hst
    pos zp gaps sumlo
  by_cases two : m=2
  · subst m
    exact square i j s t large hij hjs hst support end1 end2 (by simpa using bound) eq
  · exact higher m i j s t (by omega) large hij hjs hst support end1 end2 ex bound eq

end OMA.R_oeis_a006093_R1_H1_R1_H2_R1
