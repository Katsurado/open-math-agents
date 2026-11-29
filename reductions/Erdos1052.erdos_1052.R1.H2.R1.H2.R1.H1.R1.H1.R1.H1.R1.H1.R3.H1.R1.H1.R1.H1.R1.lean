import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R1

/-!
At exponent 16 modulo 32 all five odd factors of 65537^16+1 must be
repeated. Four of these primes expose a forbidden or already spent prime
directly. If the fifth is simple it introduces 4339. The kernel budget
excludes 4339 when repeated, and its successor would supply 5 a second
time when simple. Together with 65537 the six large primes fall short
of the strict product threshold. A seventh prime is necessary.

With three repeated primes only the exponent classes 128 modulo 256 and
512 modulo 1024 survive. Each has an explicit bound for the last prime.
The initial unitary-product transfer and valuation cases use the ancestor
reduction by Pixelstorm44. FactorDB supplied candidate factors at levels
4 and 8. The proof includes Lucas and exact divisibility certificates.
-/

namespace OMA.FermatFourComponentSupport

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private lemma prime_divisor_in_list {p : ℕ} (hp : p.Prime) (fs : List (ℕ × ℕ))
    (hd : p ∣ (fs.map fun f => f.1 ^ f.2).prod) : ∃ f ∈ fs, p ∣ f.1 := by
  induction fs with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact ⟨f, List.mem_cons_self, hp.dvd_of_dvd_pow h⟩
    · obtain ⟨g, hg, hpg⟩ := ih h
      exact ⟨g, List.mem_cons_of_mem _ hg, hpg⟩

private lemma certify_prime (p : ℕ) (a : ZMod p) (fs : List (ℕ × ℕ))
    (product : (fs.map fun f => f.1 ^ f.2).prod = p - 1)
    (verify : ∀ f ∈ fs, f.1.Prime ∧ a ^ ((p - 1) / f.1) ≠ 1)
    (full_power : a ^ (p - 1) = 1) : p.Prime := by
  refine lucas_primality p a full_power ?_
  intro q hq hdiv
  rw [← product] at hdiv
  obtain ⟨f, hfs, hqf⟩ := prime_divisor_in_list hq fs hdiv
  obtain ⟨hf, hpower⟩ := verify f hfs
  rw [(Nat.prime_dvd_prime_iff_eq hq hf).mp hqf]
  exact hpower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_65537 : Nat.Prime 65537 := by
  apply certify_prime 65537 3 [(2,16)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 65537)^32768 ≠ 1
      reduce_mod_char <;> decide
  · change (3:ZMod 65537)^65536 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_1499 : Nat.Prime 1499 := by
  apply certify_prime 1499 2 [(2,1),(7,1),(107,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 1499)^749 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 1499)^214 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 1499)^14 ≠ 1
      reduce_mod_char <;> decide
  · change (2:ZMod 1499)^1498 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_4365089 : Nat.Prime 4365089 := by
  apply certify_prime 4365089 12 [(2,5),(7,1),(13,1),(1499,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (12:ZMod 4365089)^2182544 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (12:ZMod 4365089)^623584 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (12:ZMod 4365089)^335776 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_1499,?_⟩
      change (12:ZMod 4365089)^2912 ≠ 1
      reduce_mod_char <;> decide
  · change (12:ZMod 4365089)^4365088 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_58689313 : Nat.Prime 58689313 := by
  apply certify_prime 58689313 5 [(2,5),(3,1),(11,1),(149,1),(373,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (5:ZMod 58689313)^29344656 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (5:ZMod 58689313)^19563104 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (5:ZMod 58689313)^5335392 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (5:ZMod 58689313)^393888 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (5:ZMod 58689313)^157344 ≠ 1
      reduce_mod_char <;> decide
  · change (5:ZMod 58689313)^58689312 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_41609 : Nat.Prime 41609 := by
  apply certify_prime 41609 3 [(2,3),(7,1),(743,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 41609)^20804 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 41609)^5944 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 41609)^56 ≠ 1
      reduce_mod_char <;> decide
  · change (3:ZMod 41609)^41608 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_332873 : Nat.Prime 332873 := by
  apply certify_prime 332873 3 [(2,3),(41609,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 332873)^166436 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_41609,?_⟩
      change (3:ZMod 332873)^8 ≠ 1
      reduce_mod_char <;> decide
  · change (3:ZMod 332873)^332872 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_6657461 : Nat.Prime 6657461 := by
  apply certify_prime 6657461 2 [(2,2),(5,1),(332873,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 6657461)^3328730 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 6657461)^1331492 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_332873,?_⟩
      change (2:ZMod 6657461)^20 ≠ 1
      reduce_mod_char <;> decide
  · change (2:ZMod 6657461)^6657460 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_33766642193 : Nat.Prime 33766642193 := by
  apply certify_prime 33766642193 3 [(2,4),(317,1),(6657461,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 33766642193)^16883321096 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 33766642193)^106519376 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_6657461,?_⟩
      change (3:ZMod 33766642193)^5072 ≠ 1
      reduce_mod_char <;> decide
  · change (3:ZMod 33766642193)^33766642192 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_38899171806337 : Nat.Prime 38899171806337 := by
  apply certify_prime 38899171806337 5 [(2,7),(3,2),(33766642193,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (5:ZMod 38899171806337)^19449585903168 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (5:ZMod 38899171806337)^12966390602112 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_33766642193,?_⟩
      change (5:ZMod 38899171806337)^1152 ≠ 1
      reduce_mod_char <;> decide
  · change (5:ZMod 38899171806337)^38899171806336 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_16693 : Nat.Prime 16693 := by
  apply certify_prime 16693 2 [(2,2),(3,1),(13,1),(107,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 16693)^8346 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 16693)^5564 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 16693)^1284 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 16693)^156 ≠ 1
      reduce_mod_char <;> decide
  · change (2:ZMod 16693)^16692 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_1319 : Nat.Prime 1319 := by
  apply certify_prime 1319 13 [(2,1),(659,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (13:ZMod 1319)^659 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (13:ZMod 1319)^2 ≠ 1
      reduce_mod_char <;> decide
  · change (13:ZMod 1319)^1318 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_29416339 : Nat.Prime 29416339 := by
  apply certify_prime 29416339 3 [(2,1),(3,3),(7,1),(59,1),(1319,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 29416339)^14708169 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 29416339)^9805446 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 29416339)^4202334 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 29416339)^498582 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_1319,?_⟩
      change (3:ZMod 29416339)^22302 ≠ 1
      reduce_mod_char <;> decide
  · change (3:ZMod 29416339)^29416338 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_731762088686190817 : Nat.Prime 731762088686190817 := by
  apply certify_prime 731762088686190817 5 [(2,5),(3,1),(19,2),(43,1),(16693,1),(29416339,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (5:ZMod 731762088686190817)^365881044343095408 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (5:ZMod 731762088686190817)^243920696228730272 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (5:ZMod 731762088686190817)^38513794141378464 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (5:ZMod 731762088686190817)^17017722992702112 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_16693,?_⟩
      change (5:ZMod 731762088686190817)^43836463708512 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_29416339,?_⟩
      change (5:ZMod 731762088686190817)^24876042144 ≠ 1
      reduce_mod_char <;> decide
  · change (5:ZMod 731762088686190817)^731762088686190816 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_44381 : Nat.Prime 44381 := by
  apply certify_prime 44381 2 [(2,2),(5,1),(7,1),(317,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 44381)^22190 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 44381)^8876 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 44381)^6340 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 44381)^140 ≠ 1
      reduce_mod_char <;> decide
  · change (2:ZMod 44381)^44380 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_30241 : Nat.Prime 30241 := by
  apply certify_prime 30241 11 [(2,5),(3,3),(5,1),(7,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (11:ZMod 30241)^15120 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (11:ZMod 30241)^10080 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (11:ZMod 30241)^6048 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (11:ZMod 30241)^4320 ≠ 1
      reduce_mod_char <;> decide
  · change (11:ZMod 30241)^30240 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_3529 : Nat.Prime 3529 := by
  apply certify_prime 3529 17 [(2,3),(3,2),(7,2)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (17:ZMod 3529)^1764 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (17:ZMod 3529)^1176 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (17:ZMod 3529)^504 ≠ 1
      reduce_mod_char <;> decide
  · change (17:ZMod 3529)^3528 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_3037 : Nat.Prime 3037 := by
  apply certify_prime 3037 2 [(2,2),(3,1),(11,1),(23,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 3037)^1518 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 3037)^1012 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 3037)^276 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 3037)^132 ≠ 1
      reduce_mod_char <;> decide
  · change (2:ZMod 3037)^3036 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_54667 : Nat.Prime 54667 := by
  apply certify_prime 54667 2 [(2,1),(3,2),(3037,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 54667)^27333 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 54667)^18222 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_3037,?_⟩
      change (2:ZMod 54667)^18 ≠ 1
      reduce_mod_char <;> decide
  · change (2:ZMod 54667)^54666 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_24307900219 : Nat.Prime 24307900219 := by
  apply certify_prime 24307900219 2 [(2,1),(3,2),(7,1),(3529,1),(54667,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 24307900219)^12153950109 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 24307900219)^8102633406 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 24307900219)^3472557174 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_3529,?_⟩
      change (2:ZMod 24307900219)^6888042 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_54667,?_⟩
      change (2:ZMod 24307900219)^444654 ≠ 1
      reduce_mod_char <;> decide
  · change (2:ZMod 24307900219)^24307900218 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_7350952105227791 : Nat.Prime 7350952105227791 := by
  apply certify_prime 7350952105227791 11 [(2,1),(5,1),(30241,1),(24307900219,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (11:ZMod 7350952105227791)^3675476052613895 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (11:ZMod 7350952105227791)^1470190421045558 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_30241,?_⟩
      change (11:ZMod 7350952105227791)^243079002190 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_24307900219,?_⟩
      change (11:ZMod 7350952105227791)^302410 ≠ 1
      reduce_mod_char <;> decide
  · change (11:ZMod 7350952105227791)^7350952105227790 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_9787278161463437771131 : Nat.Prime 9787278161463437771131 := by
  apply certify_prime 9787278161463437771131 2 [(2,1),(3,1),(5,1),(44381,1),(7350952105227791,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 9787278161463437771131)^4893639080731718885565 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 9787278161463437771131)^3262426053821145923710 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 9787278161463437771131)^1957455632292687554226 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_44381,?_⟩
      change (2:ZMod 9787278161463437771131)^220528563156833730 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_7350952105227791,?_⟩
      change (2:ZMod 9787278161463437771131)^1331430 ≠ 1
      reduce_mod_char <;> decide
  · change (2:ZMod 9787278161463437771131)^9787278161463437771130 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_7941317009635833532183463618657 : Nat.Prime 7941317009635833532183463618657 := by
  apply certify_prime 7941317009635833532183463618657 3 [(2,5),(13,1),(17,3),(397,1),(9787278161463437771131,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 7941317009635833532183463618657)^3970658504817916766091731809328 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 7941317009635833532183463618657)^610870539202756425552574124512 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 7941317009635833532183463618657)^467136294684460796010791977568 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 7941317009635833532183463618657)^20003317404624265824139706848 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_9787278161463437771131,?_⟩
      change (3:ZMod 7941317009635833532183463618657)^811391776 ≠ 1
      reduce_mod_char <;> decide
  · change (3:ZMod 7941317009635833532183463618657)^7941317009635833532183463618656 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_2131 : Nat.Prime 2131 := by
  apply certify_prime 2131 2 [(2,1),(3,1),(5,1),(71,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 2131)^1065 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 2131)^710 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 2131)^426 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 2131)^30 ≠ 1
      reduce_mod_char <;> decide
  · change (2:ZMod 2131)^2130 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_14379237889 : Nat.Prime 14379237889 := by
  apply certify_prime 14379237889 29 [(2,9),(3,1),(23,1),(191,1),(2131,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (29:ZMod 14379237889)^7189618944 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (29:ZMod 14379237889)^4793079296 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (29:ZMod 14379237889)^625184256 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (29:ZMod 14379237889)^75283968 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_2131,?_⟩
      change (29:ZMod 14379237889)^6747648 ≠ 1
      reduce_mod_char <;> decide
  · change (29:ZMod 14379237889)^14379237888 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_1063 : Nat.Prime 1063 := by
  apply certify_prime 1063 3 [(2,1),(3,2),(59,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 1063)^531 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 1063)^354 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 1063)^18 ≠ 1
      reduce_mod_char <;> decide
  · change (3:ZMod 1063)^1062 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_427327 : Nat.Prime 427327 := by
  apply certify_prime 427327 3 [(2,1),(3,1),(67,1),(1063,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 427327)^213663 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 427327)^142442 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 427327)^6378 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_1063,?_⟩
      change (3:ZMod 427327)^402 ≠ 1
      reduce_mod_char <;> decide
  · change (3:ZMod 427327)^427326 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_2478250459649 : Nat.Prime 2478250459649 := by
  apply certify_prime 2478250459649 3 [(2,9),(47,1),(241,1),(427327,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 2478250459649)^1239125229824 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 2478250459649)^52728733184 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 2478250459649)^10283196928 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_427327,?_⟩
      change (3:ZMod 2478250459649)^5799424 ≠ 1
      reduce_mod_char <;> decide
  · change (3:ZMod 2478250459649)^2478250459648 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_70657 : Nat.Prime 70657 := by
  apply certify_prime 70657 7 [(2,10),(3,1),(23,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (7:ZMod 70657)^35328 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (7:ZMod 70657)^23552 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (7:ZMod 70657)^3072 ≠ 1
      reduce_mod_char <;> decide
  · change (7:ZMod 70657)^70656 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_9923 : Nat.Prime 9923 := by
  apply certify_prime 9923 2 [(2,1),(11,2),(41,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 9923)^4961 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 9923)^902 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 9923)^242 ≠ 1
      reduce_mod_char <;> decide
  · change (2:ZMod 9923)^9922 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_59539 : Nat.Prime 59539 := by
  apply certify_prime 59539 2 [(2,1),(3,1),(9923,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 59539)^29769 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (2:ZMod 59539)^19846 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_9923,?_⟩
      change (2:ZMod 59539)^6 ≠ 1
      reduce_mod_char <;> decide
  · change (2:ZMod 59539)^59538 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_333894713 : Nat.Prime 333894713 := by
  apply certify_prime 333894713 3 [(2,3),(701,1),(59539,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 333894713)^166947356 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 333894713)^476312 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_59539,?_⟩
      change (3:ZMod 333894713)^5608 ≠ 1
      reduce_mod_char <;> decide
  · change (3:ZMod 333894713)^333894712 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_170376455202511 : Nat.Prime 170376455202511 := by
  apply certify_prime 170376455202511 12 [(2,1),(3,1),(5,1),(73,1),(233,1),(333894713,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (12:ZMod 170376455202511)^85188227601255 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (12:ZMod 170376455202511)^56792151734170 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (12:ZMod 170376455202511)^34075291040502 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (12:ZMod 170376455202511)^2333924043870 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (12:ZMod 170376455202511)^731229421470 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_333894713,?_⟩
      change (12:ZMod 170376455202511)^510270 ≠ 1
      reduce_mod_char <;> decide
  · change (12:ZMod 170376455202511)^170376455202510 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_15333880968225991 : Nat.Prime 15333880968225991 := by
  apply certify_prime 15333880968225991 12 [(2,1),(3,2),(5,1),(170376455202511,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (12:ZMod 15333880968225991)^7666940484112995 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (12:ZMod 15333880968225991)^5111293656075330 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (12:ZMod 15333880968225991)^3066776193645198 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_170376455202511,?_⟩
      change (12:ZMod 15333880968225991)^90 ≠ 1
      reduce_mod_char <;> decide
  · change (12:ZMod 15333880968225991)^15333880968225990 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_9113387193240421672340993 : Nat.Prime 9113387193240421672340993 := by
  apply certify_prime 9113387193240421672340993 3 [(2,9),(37,1),(137,1),(229,1),(15333880968225991,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 9113387193240421672340993)^4556693596620210836170496 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 9113387193240421672340993)^246307761979470856009216 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 9113387193240421672340993)^66521074403214756732416 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 9113387193240421672340993)^39796450625504024770048 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_15333880968225991,?_⟩
      change (3:ZMod 9113387193240421672340993)^594330112 ≠ 1
      reduce_mod_char <;> decide
  · change (3:ZMod 9113387193240421672340993)^9113387193240421672340992 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_341114881 : Nat.Prime 341114881 := by
  apply certify_prime 341114881 11 [(2,16),(3,1),(5,1),(347,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (11:ZMod 341114881)^170557440 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (11:ZMod 341114881)^113704960 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (11:ZMod 341114881)^68222976 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (11:ZMod 341114881)^983040 ≠ 1
      reduce_mod_char <;> decide
  · change (11:ZMod 341114881)^341114880 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_170557441 : Nat.Prime 170557441 := by
  apply certify_prime 170557441 11 [(2,15),(3,1),(5,1),(347,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (11:ZMod 170557441)^85278720 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (11:ZMod 170557441)^56852480 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (11:ZMod 170557441)^34111488 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (11:ZMod 170557441)^491520 ≠ 1
      reduce_mod_char <;> decide
  · change (11:ZMod 170557441)^170557440 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_6863 : Nat.Prime 6863 := by
  apply certify_prime 6863 5 [(2,1),(47,1),(73,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (5:ZMod 6863)^3431 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (5:ZMod 6863)^146 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (5:ZMod 6863)^94 ≠ 1
      reduce_mod_char <;> decide
  · change (5:ZMod 6863)^6862 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_730882049 : Nat.Prime 730882049 := by
  apply certify_prime 730882049 3 [(2,13),(13,1),(6863,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 730882049)^365441024 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 730882049)^56221696 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨prime_6863,?_⟩
      change (3:ZMod 730882049)^106496 ≠ 1
      reduce_mod_char <;> decide
  · change (3:ZMod 730882049)^730882048 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_4513793 : Nat.Prime 4513793 := by
  apply certify_prime 4513793 3 [(2,13),(19,1),(29,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 4513793)^2256896 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 4513793)^237568 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (3:ZMod 4513793)^155648 ≠ 1
      reduce_mod_char <;> decide
  · change (3:ZMod 4513793)^4513792 = 1
    reduce_mod_char

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_4339 : Nat.Prime 4339 := by
  apply certify_prime 4339 10 [(2,1),(3,2),(241,1)] (by decide)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num),?_⟩
      change (10:ZMod 4339)^2169 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (10:ZMod 4339)^1446 ≠ 1
      reduce_mod_char <;> decide
    · refine ⟨(by norm_num),?_⟩
      change (10:ZMod 4339)^18 ≠ 1
      reduce_mod_char <;> decide
  · change (10:ZMod 4339)^4338 = 1
    reduce_mod_char

private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)

private theorem comp {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hd : p ∣ n) :
    p^n.factorization p+1 ∣ 2*n := by
  rw [← prod_eq_two_mul h, add_comm]
  exact Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r)
    (Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩)

private theorem liftPrime {n p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ 2*n) : p ∣ n :=
  ((Nat.coprime_primes hp Nat.prime_two).mpr hne).dvd_of_dvd_mul_left hd

private theorem simple {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hn : ¬ p^2 ∣ n) : n.factorization p = 1 := by
  have := hp.factorization_pos_of_dvd h.2.ne' hd
  have := mt (hp.pow_dvd_iff_le_factorization h.2.ne').mpr hn
  omega

private theorem seed {e k r : ℕ} (he : e % (2*k) = k) (hr : r ∣ 65537^k+1) :
    r ∣ 65537^e+1 := by
  have eqn := Nat.div_add_mod e (2*k)
  rw [he] at eqn
  have heq : k*(2*(e/(2*k))+1) = e := by
    calc
      _ = (2*k)*(e/(2*k))+k := by ring
      _ = e := eqn
  have ho : Odd (2*(e/(2*k))+1) := ⟨_,rfl⟩
  have hd := ho.nat_add_dvd_pow_add_pow ((65537:ℕ)^k) 1
  rw [one_pow, ←pow_mul, heq] at hd
  exact hr.trans hd

theorem kernel_size {S : Finset ℕ} {z : ℕ} (hz : z ∈ S)
    (hg : ∀ x ∈ S, S.card + 3 ≤ x)
    (budget : ∏ x ∈ S, (((x : ℚ)+1)/((x : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097) :
    2101 * S.card + 6299 ≤ 4*z := by
  let f := fun x : ℕ => (((x : ℚ)+1)/((x : ℚ)-2-(S.card : ℚ)))
  have pos (x : ℕ) (h : x ∈ S) : 0 < (x:ℚ)-2-(S.card:ℚ) := by
    have hb : (S.card:ℚ) + 3 ≤ x := by exact_mod_cast hg x h
    linarith
  have one (x : ℕ) (h : x ∈ S) : 1 ≤ f x := by
    apply (le_div_iff₀ (pos x h)).mpr
    have hcard : (0:ℚ) ≤ S.card := by positivity
    linarith
  have hle : f z ≤ ∏ x ∈ S, f x := by
    simpa using (Finset.prod_le_prod_of_subset_of_one_le
      (Finset.singleton_subset_iff.mpr hz)
      (fun x (h : x ∈ ({z}:Finset ℕ)) => (one x ((Finset.singleton_subset_iff.mpr hz) h)).trans' zero_le_one)
      (fun x hx _ => one x hx) : (∏ x ∈ ({z}:Finset ℕ), f x) ≤ ∏ x ∈ S, f x)
  have h := (div_le_iff₀ (pos z hz)).mp (hle.trans budget)
  have h' : (2101:ℚ) * S.card + 6299 ≤ 4*z := by linarith
  exact_mod_cast h'

private theorem one_more {S B : Finset ℕ} {m : ℕ} (hb : B ⊆ S) (size : S.card = B.card+1)
    (thick : (5001/5000:ℚ) < ∏ z ∈ S, (1+5/(z:ℚ)))
    (num : (1+5/((m:ℚ)+1))*(∏ z ∈ B,(1+5/(z:ℚ))) ≤ 5001/5000) :
    ∃ z, z ∉ B ∧ z ≤ m ∧ S=insert z B := by
  have card := Finset.card_sdiff_add_card_eq_card hb
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (show (S \ B).card=1 by omega)
  have mem : z ∈ S \ B := by rw [hz] <;> simp
  have out := (Finset.mem_sdiff.mp mem).2
  have same : S=insert z B := by
    ext p
    by_cases h : p ∈ B
    · exact ⟨fun _ => Finset.mem_insert_of_mem h, fun _ => hb h⟩
    · have hiff : p ∈ S ↔ p=z := by
        have eq : p ∈ S \ B ↔ p ∈ ({z}:Finset ℕ) := by rw [hz]
        simpa [h] using eq
      simpa [h] using hiff
  refine ⟨z,out,?_,same⟩
  by_contra! large
  have hp : (m:ℚ)+1 ≤ z := by exact_mod_cast (show m+1≤z by omega)
  have pos : (0:ℚ)<(m:ℚ)+1 := by positivity
  have inv : (5:ℚ)/z ≤ 5/((m:ℚ)+1) := by
    rw [div_le_div_iff₀ (pos.trans_le hp) pos]
    linarith
  rw [same,Finset.prod_insert out] at thick
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right (add_le_add_left inv 1)
    (Finset.prod_nonneg (fun p _ => by positivity))).trans num)) thick

private theorem small_square_free {n : ℕ} {S : Finset ℕ}
    (mem : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) (big : ∀ p ∈ S,128 ≤ p)
    {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (hl : p<128) : ¬p^2 ∣ n :=
  fun h => (not_le_of_gt hl) (big p ((mem p).2 ⟨pp,p2,h⟩))

private theorem spent {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) (big : ∀ p ∈ S,128 ≤ p)
    {z p r : ℕ} (zp : z.Prime) (zd : z ∣ n) (pp : p.Prime) (pd : p ∣ n)
    (p2 : p≠2) (pl : p<128) (diff : z≠p) (rp : r.Prime) (r2 : r≠2) (rl : r<128) (rd : r ∣ p+1) :
    ¬ r ∣ z^n.factorization z+1 :=
  collision hn (Nat.mem_primeFactors.mpr ⟨zp,zd,hn.2.ne'⟩) (Nat.mem_primeFactors.mpr ⟨pp,pd,hn.2.ne'⟩)
    diff (simple hn pp pd (small_square_free mem big pp p2 pl)) rp r2 (small_square_free mem big rp r2 rl) rd

private theorem child {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) {p r : ℕ} (pp : p.Prime) (p2 : p≠2)
    (pd : p ∣ n) (no : p ∉ S) (rp : r.Prime) (r2 : r≠2) (rd : r ∣ p+1) : r ∣ n := by
  have c := comp hn pp pd
  have ns : ¬ p^2 ∣ n := fun h => no ((mem p).2 ⟨pp,p2,h⟩)
  rw [simple hn pp pd ns,pow_one] at c
  exact liftPrime rp r2 (rd.trans c)

private theorem blocked_child {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) {p r : ℕ} (pp : p.Prime) (p2 : p≠2)
    (pd : p ∣ n) (rp : r.Prime) (r2 : r≠2) (rd : r ∣ p+1) (ban : ¬r ∣ n) : p ∈ S := by
  by_contra no
  exact ban (child hn mem pp p2 pd no rp r2 rd)

theorem all_five {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n)
    (big : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (budget : (∏ p ∈ S, (((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097)
    (thick : (5001/5000:ℚ) < ∏ p ∈ S, (1+5/(p:ℚ)))
    (five : 5 ∣ n) (nineteen : 19 ∣ n) (sqF : 65537^2 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) (cl : n.factorization 65537 % 32=16) :
    ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ) ⊆ S ∧ 7 ≤ S.card ∧ (S.card=7 → ∃ z, z ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ) ∧ z ≤ 40827 ∧ S=insert z ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ)) := by
  have f : 65537 ∈ S := (mem _).2 ⟨prime_65537,by decide,sqF⟩
  have fd := (dvd_pow_self 65537 (by decide : 2 ≠ 0)).trans sqF
  have get {p k : ℕ} (pp : p.Prime) (p2 : p≠2) (cls : n.factorization 65537 % (2*k)=k)
      (factor : p ∣ 65537^k+1) : p ∣ n :=
    liftPrime pp p2 ((seed cls factor).trans (comp hn prime_65537 fd))
  have low := fun p (hp : p ∈ S) => (big p hp).1
  have ban {p : ℕ} (pp : p.Prime) (bound : p<2100)
      (outside : ¬(p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607)) : ¬p ∣ n :=
    fun hd => outside (small p pp hd bound)
  have three {p : ℕ} (pp : p.Prime) (pd : p ∣ n) (ne : p≠5) : ¬3 ∣ p^n.factorization p+1 :=
    spent hn mem low pp pd (by decide : Nat.Prime 5) five (by decide) (by decide) ne
      (by decide : Nat.Prime 3) (by decide) (by decide) (by decide)
  have factors : 65537^16+1 = 2*4365089*58689313*38899171806337*731762088686190817*7941317009635833532183463618657 := by decide +kernel
  have d4365089 := get prime_4365089 (by decide) (k:=16) cl (by rw [factors] <;> decide +kernel)
  have d58689313 := get prime_58689313 (by decide) (k:=16) cl (by rw [factors] <;> decide +kernel)
  have d38899171806337 := get prime_38899171806337 (by decide) (k:=16) cl (by rw [factors] <;> decide +kernel)
  have d731762088686190817 := get prime_731762088686190817 (by decide) (k:=16) cl (by rw [factors] <;> decide +kernel)
  have d7941317009635833532183463618657 := get prime_7941317009635833532183463618657 (by decide) (k:=16) cl (by rw [factors] <;> decide +kernel)
  have s4365089 := blocked_child hn mem prime_4365089 (by decide) d4365089
    (by decide : Nat.Prime 17) (by decide) (by decide) (ban (by decide) (by decide) (by decide))
  have s38899171806337 := blocked_child hn mem prime_38899171806337 (by decide) d38899171806337
    (by decide : Nat.Prime 23) (by decide) (by decide) (ban (by decide) (by decide) (by decide))
  have s731762088686190817 := blocked_child hn mem prime_731762088686190817 (by decide) d731762088686190817
    (by decide : Nat.Prime 131) (by decide) (by decide) (ban (by decide) (by decide) (by decide))
  have s7941317009635833532183463618657 : 7941317009635833532183463618657 ∈ S := by
    by_contra no
    have he := simple hn prime_7941317009635833532183463618657 d7941317009635833532183463618657 (fun h => no ((mem _).2 ⟨prime_7941317009635833532183463618657,by decide,h⟩))
    have h := three prime_7941317009635833532183463618657 d7941317009635833532183463618657 (by decide)
    rw [he,pow_one] at h
    exact h (by decide)
  have no4339 : ¬4339 ∣ n := by
    intro hd
    by_cases rep : 4339 ∈ S
    · have sub : ({4339,65537,4365089,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ) ⊆ S := by
        simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
        exact ⟨rep,f,s4365089,s38899171806337,s731762088686190817,s7941317009635833532183463618657⟩
      have cc := Finset.card_le_card sub
      have six : ({4339,65537,4365089,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ).card=6 := by decide
      have size := kernel_size rep (fun p h => (big p h).2) budget
      omega
    · have one := simple hn prime_4339 hd (fun h => rep ((mem _).2 ⟨prime_4339,by decide,h⟩))
      have nope := spent hn mem low prime_4339 hd (by decide : Nat.Prime 19) nineteen
        (by decide) (by decide) (by decide) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide)
      rw [one,pow_one] at nope
      exact nope (by decide)
  have s58689313 := blocked_child hn mem prime_58689313 (by decide) d58689313
    prime_4339 (by decide) (by decide) no4339
  have sub : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨f,s4365089,s58689313,s38899171806337,s731762088686190817,s7941317009635833532183463618657⟩
  have cs : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ).card=6 := by decide
  have seven : 7 ≤ S.card := by
    by_contra! smallCard
    have same := Finset.eq_of_subset_of_card_le sub (by omega)
    rw [← same] at thick
    exact (not_lt_of_ge (by decide +kernel : (∏ p ∈ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ), (1+5/(p:ℚ))) ≤ 5001/5000)) thick
  refine ⟨sub,seven,?_⟩
  intro h
  exact one_more sub (by omega) thick (by decide +kernel)

private theorem lift_twice {e k : ℕ} (hk : 0 < k) (hd : k ∣ e) (hm : e%(2*k) ≠ k) :
    2*k ∣ e := by
  obtain ⟨t,rfl⟩ := hd
  rcases Nat.even_or_odd t with ⟨u,hu⟩ | ⟨u,hu⟩
  · exact ⟨u,by rw [hu]; ring⟩
  · exfalso
    apply hm
    rw [hu,show k*(2*u+1) = k+2*k*u by ring,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

private theorem last_lower {S B : Finset ℕ} {z l : ℕ} (out : z ∉ B)
    (shape : S=insert z B) (three : S.card=3) (high : 8 ≤ z) (lbig : 6 < l)
    (budget : (∏ p ∈ S,(((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097)
    (pos : (0:ℚ) ≤ ∏ p ∈ B, (((p:ℚ)+1)/((p:ℚ)-2-3)))
    (bad : (2101/2097:ℚ) < ((l:ℚ)/((l:ℚ)-6)) * ∏ p ∈ B, (((p:ℚ)+1)/((p:ℚ)-2-3))) : l ≤ z := by
  by_contra! lt
  rw [three,shape,Finset.prod_insert out] at budget
  have lo : (8:ℚ) ≤ z := by exact_mod_cast high
  have hl : (6:ℚ) < l := by exact_mod_cast lbig
  have le : (z:ℚ)+1 ≤ l := by exact_mod_cast (show z+1≤l by omega)
  have block : ((l:ℚ)/((l:ℚ)-6)) ≤ ((z:ℚ)+1)/((z:ℚ)-2-3) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right block pos).trans budget)) bad

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem three_primes {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n)
    (big : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (budget : (∏ p ∈ S, (((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097)
    (thick : (5001/5000:ℚ) < ∏ p ∈ S, (1+5/(p:ℚ)))
    (five : 5 ∣ n) (nineteen : 19 ∣ n) (sqF : 65537^2 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) (hlo : ¬8192 ∣ n.factorization 65537)
    (wit : ∃ w ∈ ({4365089,14379237889,2478250459649,70657}:Finset ℕ), w^2 ∣ n ∧ Even (n.factorization w)) (size : S.card=3) :
    (n.factorization 65537 % 256=128 ∧ ∃ z, 3310 ≤ z ∧ z ≤ 40421 ∧ S=insert z ({65537,14379237889}:Finset ℕ)) ∨
    (n.factorization 65537 % 1024=512 ∧ ∃ z, 3472 ≤ z ∧ z ≤ 94465 ∧ S=insert z ({65537,70657}:Finset ℕ)) := by
  have f : 65537 ∈ S := (mem _).2 ⟨prime_65537,by decide,sqF⟩
  have fd := (dvd_pow_self 65537 (by decide : 2 ≠ 0)).trans sqF
  have get {p k : ℕ} (pp : p.Prime) (p2 : p≠2) (cls : n.factorization 65537 % (2*k)=k)
      (factor : p ∣ 65537^k+1) : p ∣ n :=
    liftPrime pp p2 ((seed cls factor).trans (comp hn prime_65537 fd))
  have low := fun p (hp : p ∈ S) => (big p hp).1
  have ban {p : ℕ} (pp : p.Prime) (bound : p<2100)
      (outside : ¬(p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607)) : ¬p ∣ n :=
    fun hd => outside (small p pp hd bound)
  have three {p : ℕ} (pp : p.Prime) (pd : p ∣ n) (ne : p≠5) : ¬3 ∣ p^n.factorization p+1 :=
    spent hn mem low pp pd (by decide : Nat.Prime 5) five (by decide) (by decide) ne
      (by decide : Nat.Prime 3) (by decide) (by decide) (by decide)
  let e := n.factorization 65537
  have exclude {q : ℕ} (hq : 94465 < q) (outside : q ∉ ({4365089,14379237889,2478250459649,70657}:Finset ℕ)) : q ∉ S := by
    obtain ⟨w,hw,sq,_⟩ := wit
    have wp : w.Prime := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl|rfl|rfl <;> first | exact prime_4365089 | exact prime_14379237889 | exact prime_2478250459649 | exact prime_70657
    have wl : 65537 < w := (by decide : ∀ x ∈ ({4365089,14379237889,2478250459649,70657}:Finset ℕ), 65537<x) w hw
    have sw := (mem w).2 ⟨wp,by omega,sq⟩
    have sub : ({65537,w}:Finset ℕ) ⊆ S := by
      simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro f sw
    have neq : (65537:ℕ)≠w := by omega
    have cnt : ({65537,w}:Finset ℕ).card=2 := Finset.card_pair neq
    have cutoff : (1+5/((94465:ℚ)+1))*(∏ p ∈ ({65537,w}:Finset ℕ),(1+5/(p:ℚ))) ≤ 5001/5000 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl|rfl|rfl <;> decide +kernel
    obtain ⟨z,_,bound,same⟩ := one_more sub (by omega) thick cutoff
    intro hqS
    rw [same] at hqS
    simp only [Finset.mem_insert,Finset.mem_singleton] at hqS
    rcases hqS with eq|eq|eq
    · omega
    · omega
    · exact outside (by simpa only [eq] using hw)
  by_cases h7 : e % 256=128
  · left
    have wd := get prime_14379237889 (by decide) (k:=128) h7 (by decide +kernel)
    have ws := blocked_child hn mem prime_14379237889 (by decide) wd (by decide : Nat.Prime 83) (by decide) (by decide) (ban (by decide) (by decide) (by decide))
    have sub : ({65537,14379237889}:Finset ℕ) ⊆ S := by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro f ws
    have count : ({65537,14379237889}:Finset ℕ).card=2 := by decide
    obtain ⟨z,out,bound,shape⟩ := one_more sub (m:=40421) (by omega) thick (by decide +kernel)
    have zS : z ∈ S := by rw [shape] <;> exact Finset.mem_insert_self ..
    have zbig := low z zS
    have lower := last_lower (l:=3310) out shape size (by omega) (by decide) budget (by decide +kernel) (by decide +kernel)
    exact ⟨h7,z,lower,bound,shape⟩
  by_cases h9 : e % 1024=512
  · right
    have wd := get prime_70657 (by decide) (k:=512) h9 (by decide +kernel)
    have ws := blocked_child hn mem prime_70657 (by decide) wd (by decide : Nat.Prime 103) (by decide) (by decide) (ban (by decide) (by decide) (by decide))
    have sub : ({65537,70657}:Finset ℕ) ⊆ S := by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro f ws
    have count : ({65537,70657}:Finset ℕ).card=2 := by decide
    obtain ⟨z,out,bound,shape⟩ := one_more sub (m:=94465) (by omega) thick (by decide +kernel)
    have zS : z ∈ S := by rw [shape] <;> exact Finset.mem_insert_self ..
    have zbig := low z zS
    have lower := last_lower (l:=3472) out shape size (by omega) (by decide) budget (by decide +kernel) (by decide +kernel)
    exact ⟨h9,z,lower,bound,shape⟩
  exfalso
  have h4 : e%32 ≠ 16 := by
    intro h
    have ⟨_,seven,_⟩ := all_five hn mem big budget thick five nineteen sqF h
    omega
  have sat5 : ¬5 ∣ 65537^e+1 := spent hn mem low prime_65537 fd (by decide : Nat.Prime 19) nineteen
    (by decide) (by decide) (by decide) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide)
  have h0 : e%2 ≠ 1 := by
    intro he
    have hd := get (by norm_num : Nat.Prime 11) (by decide) (k := 1) he (by decide +kernel)
    exact ban 11 (by norm_num : Nat.Prime 11) (by decide) (by decide) hd

  have h1 : e%4 ≠ 2 := by
    intro he

    exact sat5 (seed (k := 2) he (by decide))

  have h2 : e%8 ≠ 4 := by
    intro he
    have hd := get (by norm_num : Nat.Prime 17) (by decide) (k := 4) he (by decide +kernel)
    exact ban 17 (by norm_num : Nat.Prime 17) (by decide) (by decide) hd

  have h3 : e%16 ≠ 8 := by
    intro he
    have hd := get (by norm_num : Nat.Prime 257) (by decide) (k := 8) he (by decide +kernel)
    exact ban 257 (by norm_num : Nat.Prime 257) (by decide) (by decide) hd

  have h5 : e%64 ≠ 32 := by
    intro he
    have hd := get (by norm_num : Nat.Prime 1409) (by decide) (k := 32) he (by decide +kernel)
    exact ban 1409 (by norm_num : Nat.Prime 1409) (by decide) (by decide) hd

  have h6 : e%128 ≠ 64 := by
    intro he
    have hd := get (by norm_num : Nat.Prime 641) (by decide) (k := 64) he (by decide +kernel)
    exact ban 641 (by norm_num : Nat.Prime 641) (by decide) (by decide) hd

  have h8 : e%512 ≠ 256 := by
    intro hx
    have pd := get prime_9113387193240421672340993 (by decide) (k:=256) hx (by decide +kernel)
    have no := exclude (q:=9113387193240421672340993) (by decide) (by decide)
    exact no (blocked_child hn mem prime_9113387193240421672340993 (by decide) pd (by decide : Nat.Prime 13) (by decide) (by decide) (ban (by decide) (by decide) (by decide)))
  have h10 : e%2048 ≠ 1024 := by
    intro hx
    have pd := get prime_341114881 (by decide) (k:=1024) hx (by decide +kernel)
    have no := exclude (q:=341114881) (by decide) (by decide)
    have rd := child hn mem prime_341114881 (by decide) pd no prime_170557441 (by decide) (by decide)
    have nx := exclude (q:=170557441) (by decide) (by decide)
    exact nx (blocked_child hn mem prime_170557441 (by decide) rd (by decide : Nat.Prime 11) (by decide) (by decide) (ban (by decide) (by decide) (by decide)))
  have h11 : e%4096 ≠ 2048 := by
    intro hx
    have pd := get prime_730882049 (by decide) (k:=2048) hx (by decide +kernel)
    have no := exclude (q:=730882049) (by decide) (by decide)
    have h := three prime_730882049 pd (by decide)
    have one := simple hn prime_730882049 pd (fun s => no ((mem _).2 ⟨prime_730882049,by decide,s⟩))
    rw [one,pow_one] at h
    exact h (by decide)
  have h12 : e%8192 ≠ 4096 := by
    intro hx
    have pd := get prime_4513793 (by decide) (k:=4096) hx (by decide +kernel)
    have no := exclude (q:=4513793) (by decide) (by decide)
    have h := three prime_4513793 pd (by decide)
    have one := simple hn prime_4513793 pd (fun s => no ((mem _).2 ⟨prime_4513793,by decide,s⟩))
    rw [one,pow_one] at h
    exact h (by decide)
  have d1 : 1 ∣ e := one_dvd _
  have d2 : 2 ∣ e := lift_twice (by decide) d1 h0
  have d4 : 4 ∣ e := lift_twice (by decide) d2 h1
  have d8 : 8 ∣ e := lift_twice (by decide) d4 h2
  have d16 : 16 ∣ e := lift_twice (by decide) d8 h3
  have d32 : 32 ∣ e := lift_twice (by decide) d16 h4
  have d64 : 64 ∣ e := lift_twice (by decide) d32 h5
  have d128 : 128 ∣ e := lift_twice (by decide) d64 h6
  have d256 : 256 ∣ e := lift_twice (by decide) d128 h7
  have d512 : 512 ∣ e := lift_twice (by decide) d256 h8
  have d1024 : 1024 ∣ e := lift_twice (by decide) d512 h9
  have d2048 : 2048 ∣ e := lift_twice (by decide) d1024 h10
  have d4096 : 4096 ∣ e := lift_twice (by decide) d2048 h11
  have d8192 : 8192 ∣ e := lift_twice (by decide) d4096 h12
  exact hlo d8192

end OMA.FermatFourComponentSupport

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R1_H1_R1

open OMA.FermatFourComponentSupport

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 176 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    (∃ p ∈ ({4365089, 14379237889, 2478250459649, 70657} : Finset ℕ),
      p ^ 2 ∣ n ∧ Even (n.factorization p)) →
    S.card=3 → (n.factorization 65537 % 256=128 ∧ ∃ z, 3310 ≤ z ∧ z ≤ 40421 ∧ S=insert z ({65537,14379237889}:Finset ℕ)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 176 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    (∃ p ∈ ({4365089, 14379237889, 2478250459649, 70657} : Finset ℕ),
      p ^ 2 ∣ n ∧ Even (n.factorization p)) →
    S.card=3 → (n.factorization 65537 % 1024=512 ∧ ∃ z, 3472 ≤ z ∧ z ≤ 94465 ∧ S=insert z ({65537,70657}:Finset ℕ)) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 176 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    (∃ p ∈ ({4365089, 14379237889, 2478250459649, 70657} : Finset ℕ),
      p ^ 2 ∣ n ∧ Even (n.factorization p)) →
    4 ≤ S.card →
    (n.factorization 65537 % 32=16 → ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ) ⊆ S ∧ 7 ≤ S.card ∧ (S.card=7 → ∃ z, z ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ) ∧ z ≤ 40827 ∧ S=insert z ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ))) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨D,hD⟩
  refine ⟨max (max A B) D,?_⟩
  intro n hn ns S mem big budget four three five seven nineteen adm sixteen skip thirtyone small two23 six07 ha thick two cls sqF hlo card no3 no7 wit
  by_cases size : S.card=3
  · have corners := three_primes hn mem big budget thick five nineteen sqF small hlo wit size
    rcases corners with leftSide | rightSide
    · exact (hA n hn ns S mem big budget four three five seven nineteen adm sixteen skip thirtyone small two23 six07 ha thick two cls sqF hlo card no3 no7 wit size leftSide).trans ((le_max_left A B).trans (le_max_left _ _))
    · exact (hB n hn ns S mem big budget four three five seven nineteen adm sixteen skip thirtyone small two23 six07 ha thick two cls sqF hlo card no3 no7 wit size rightSide).trans ((le_max_right A B).trans (le_max_left _ _))
  · have special := all_five hn mem big budget thick five nineteen sqF small
    exact (hD n hn ns S mem big budget four three five seven nineteen adm sixteen skip thirtyone small two23 six07 ha thick two cls sqF hlo card no3 no7 wit (by omega) special).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R1_H1_R1
