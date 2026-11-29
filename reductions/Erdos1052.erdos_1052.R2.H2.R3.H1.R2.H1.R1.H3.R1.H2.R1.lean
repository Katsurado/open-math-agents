import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1

/-!
In the shifted-prime graph, follow a residue-three prime through a shift
that has exactly one such child, whenever its other odd factors multiply
to one modulo five and its binary exponent is odd. This allows branching
with neutral cofactors. Every continuation preserves the residue three.
Distinct Mersenne starts cannot reach the same vertex on these paths.

An exceptional exit with a single residue-three child costs at most one
start. So does a shift divisible by a prime r congruent to four modulo
five. Each such r uses a factor of five in 1+r, and r can occur in only
one shift. All other exits contain two distinct quadratic nonresidues
modulo five. Either two children are three modulo five, or the unique
such child meets a child two modulo five in a regular squarefree shift.
The two remaining bounds are necessary as well as sufficient.

The exceptional-vertex and modular-transition lemmas are from the parent.
The backwards uniqueness proof is from the parallel binary-chain reduction
R2.H2.R3.H1.R1.H2.R1.H1.R1.H2.R1.
-/

namespace OMA.MersenneSharedShift

open Finset Relation
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1 (odd_ledger shift_frequency exceptional_count regular_factors interior_regular_shape interior_five_trap trace_vertex)

private theorem starting_point {R : ℕ → ℕ → Prop}
    (unique : ∀ {x y z}, R x z → R y z → x = y) {i j z : ℕ}
    (hi : ∀ w, ¬ R w i) (hj : ∀ w, ¬ R w j)
    (p : ReflTransGen R i z) (q : ReflTransGen R j z) : i = j := by
  induction p with
  | refl =>
    rcases q.cases_tail with eq | ⟨w,_,edge⟩
    · exact eq
    · exact (hi w edge).elim
  | @tail y z prev edge ih =>
    rcases q.cases_tail with eq | ⟨w,other,last⟩
    · exact (hj y (eq ▸ edge)).elim
    · have eq := unique edge last
      subst w
      exact ih other

private theorem other_residue {P : Finset ℕ} {d s : ℕ} (hs : s ∈ P) (spos : 0 < s)
    (fac : d=∏ r ∈ P,r) (non : (d/s)%5≠1)
    (zero : ∀ r ∈ P, r%5≠0) (four : ∀ r ∈ P, r%5≠4)
    (three : ∀ r ∈ P, r%5=3 → r=s) : ∃ r ∈ P, r≠s ∧ r%5=2 := by
  by_contra! no
  have all : (∏ r ∈ P.erase s,r) ≡ 1 [MOD 5] := by
    apply Nat.ModEq.prod_one
    intro r hr
    obtain ⟨neq,rP⟩ := mem_erase.mp hr
    have a := zero r rP
    have b := four r rP
    have c : r%5≠3 := fun h => neq (three r rP h)
    have e := no r rP neq
    change r%5=1
    omega
  have eq : d/s=∏ r ∈ P.erase s,r := by
    rw [fac,← Finset.mul_prod_erase P (fun r : ℕ => r) hs,Nat.mul_div_cancel_left _ spos]
  exact non (by simpa only [eq] using all)

private theorem fourth_class_cost {a c u : ℕ} {S : Finset ℕ} (hc : c≠0) (hu : u≠0)
    (hp : ∀ r∈S, r.Prime ∧ ¬r∣2^a*c) (low : ∀ r∈S,3≤r)
    (bal : u*(∏ q∈S,(1+q))=(2*(2^a*c))*(∏ q∈S,q)) :
    let D := S.filter (fun r => r%5=4)
    (D.biUnion (fun r => S.filter (fun t => r∣1+t))).card ≤ c.factorization 5+1 := by
  classical
  intro D
  have freq {r : ℕ} (pr : r.Prime) (ne : r≠2) :
      (S.filter (fun t => r∣1+t)).card ≤ c.factorization r+(if r∈S then 1 else 0) := by
    have eq := odd_ledger hc hu (fun q hq => (hp q hq).1) bal pr ne
    have h := @shift_frequency S r pr
    omega
  have sub : D ⊆ S.filter (fun t => 5∣1+t) := by
    intro r hr
    obtain ⟨rs,rm⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨rs,Nat.dvd_of_mod_eq_zero (by omega)⟩
  have n := freq (by decide : Nat.Prime 5) (by decide)
  have size := card_le_card sub
  have cap : D.card ≤ c.factorization 5+1 := by split_ifs at n <;> omega
  refine card_biUnion_le.trans (le_trans ?_ cap)
  calc ∑ r ∈ D, (S.filter (fun t => r∣1+t)).card
      ≤ ∑ _r ∈ D, 1 := by
        apply sum_le_sum
        intro r hr
        have rs := (mem_filter.mp hr).1
        have rr := low r rs
        have free : ¬r∣c := fun h => (hp r rs).2 (h.trans (dvd_mul_left _ _))
        simpa only [Nat.factorization_eq_zero_of_not_dvd free,if_pos rs,zero_add] using
          freq (hp r rs).1 (show r≠2 by omega)
    _ = D.card := by simp

private theorem count_exits {A F : Finset ℕ} {C : ℕ → Finset ℕ} {R : ℕ → ℕ → Prop}
    {B M : ℕ → Prop}
    (pred : ∀ {r s t}, R r t → R s t → r=s)
    (start : ∀ p∈A, ∀ r, ¬R r p)
    (exit : ∀ p∈A, B p ∨ M p ∨ ∃ t∈F, ∃ s, C t={s} ∧ ReflTransGen R p s) :
    A.card ≤ (@Finset.filter ℕ B (fun _ => Classical.propDecidable _) A).card +
      (@Finset.filter ℕ M (fun _ => Classical.propDecidable _) A).card + F.card := by
  classical
  let hit := fun t => A.filter (fun p => ∃ s, C t={s} ∧ ReflTransGen R p s)
  have one (t : ℕ) : (hit t).card ≤ 1 := by
    apply card_le_one.mpr
    intro p ph q qh
    obtain ⟨pa,s,eq,sp⟩ := mem_filter.mp ph
    obtain ⟨qa,w,eq',wq⟩ := mem_filter.mp qh
    have sw : s=w := Finset.singleton_inj.mp (eq.symm.trans eq')
    subst w
    exact starting_point pred (start p pa) (start q qa) sp wq
  have cost : (F.biUnion hit).card ≤ F.card := by
    apply card_biUnion_le.trans
    calc (∑ t ∈ F,(hit t).card) ≤ ∑ _t ∈ F, 1 := sum_le_sum fun t _ => one t
         _ = F.card := by simp
  have cover : A ⊆ (A.filter B ∪ A.filter M) ∪ F.biUnion hit := by
    intro p hp
    rcases exit p hp with b | m | ⟨t,tf,s,eq,path⟩
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,b⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,m⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨t,tf,mem_filter.mpr ⟨hp,s,eq,path⟩⟩)
  exact (card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) cost))

theorem first_merger_bound {a c σ u : ℕ} {S A : Finset ℕ} (hc : c≠0) (hu : u≠0)
    (σpos : 0<σ) (shape : u=(2^a+1)*σ)
    (hp : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c) (low : ∀ r∈S, 3≤r)
    (bal : u*(∏ q∈S,(1+q))=(2*(2^a*c))*(∏ q∈S,q))
    (data : ∀ p∈A, p∈S ∧ 5<p ∧ p%5=3 ∧ ¬p∣2^a+1 ∧ σ<p ∧
       ∃ q : ℕ, q.Prime ∧ q%5=2 ∧ ordCompl[2](1+p)=q) :
    let d := fun t : ℕ => ordCompl[2](1+t)
    let j := fun t : ℕ => (1+t).factorization 2
    let E := S.filter (fun v => v%3≠1 ∨ ∃ r∈(1+v).primeFactors, r≠2 ∧ (r∉S ∨ r%3≠1))
    let C := fun t : ℕ => S.filter (fun r => r%5=3 ∧ r∣1+t)
    let R := fun r t : ℕ => t∈S ∧ r<t ∧ C t={r} ∧ (d t/r)%5=1 ∧ Odd (j t)
    let B := fun p : ℕ => ∃ s t : ℕ, ReflTransGen R p s ∧ t∈S ∧ s<t ∧ s∈C t ∧ 2≤(C t).card
    let M := fun p : ℕ => ∃ s t : ℕ, ReflTransGen R p s ∧ t∈S ∧ t∉E ∧ s<t ∧ C t={s} ∧
      (d t/s)%5≠1 ∧ (∀ w∈(d t).primeFactors,w%5≠4) ∧
      ∃ r∈S, r%3=1 ∧ r%5=2 ∧ s*r∣d t
    A.card ≤ (A.filter B).card + (A.filter M).card +
      ((∑ r∈c.primeFactors,c.factorization r)+2*(c.factorization 3+1)+2 + (c.factorization 5+1)) := by
  classical
  intro d j E C R B M
  let D := S.filter (fun r => r%5=4)
  let F := D.biUnion (fun r => S.filter (fun t => r∣1+t))
  have thin : F.card ≤ c.factorization 5+1 := fourth_class_cost hc hu hp low bal
  have ecost : E.card ≤ (∑ r∈c.primeFactors,c.factorization r)+2*(c.factorization 3+1)+2 := exceptional_count hc hu hp bal
  have rp (r : ℕ) (rs : r∈S) : r.Prime ∧ r≠2 := ⟨(hp r rs).1,by have := low r rs; omega⟩
  have oddS {r : ℕ} (rs : r∈S) : ¬2∣r := fun h =>
    (rp r rs).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (rp r rs).1).mp h).symm
  have pred {r s t : ℕ} (er : R r t) (es : R s t) : r=s :=
    Finset.singleton_inj.mp (er.2.2.1.symm.trans es.2.2.1)
  have get (r t : ℕ) (single : C t={r}) : r∈S ∧ r%5=3 ∧ r∣1+t := by
    have hr : r∈C t := by rw [single] <;> simp
    exact mem_filter.mp hr
  have start (p : ℕ) (pa : p∈A) (r : ℕ) (edge : R r p) : False := by
    obtain ⟨_,_,_,_,_,q,qp,q5,form⟩ := data p pa
    obtain ⟨rs,r5,hit⟩ := get r p edge.2.2.1
    have fac := Nat.dvd_ordCompl_of_dvd_not_dvd hit (oddS rs)
    rw [form] at fac
    have eq := (Nat.prime_dvd_prime_iff_eq (rp r rs).1 qp).mp fac
    omega
  have advance {r t : ℕ} (edge : R r t) (large : 5<r) (res : r%5=3) :
      t%5=3 ∧ j t%4=3 ∧ ∀ k : ℕ, ¬t∣2^k+1 := by
    obtain ⟨ts,lt,single,neutral,odd⟩ := edge
    obtain ⟨rs,_,hit⟩ := get r t single
    have div := Nat.dvd_ordCompl_of_dvd_not_dvd hit (oddS rs)
    have full : t+1=2^(j t)*d t := (Nat.add_comm t 1).trans (Nat.ordProj_mul_ordCompl_eq_self (1+t) 2).symm
    exact interior_five_trap (hp t ts).1 (large.trans lt) odd full div neutral res
  have exits (p : ℕ) (pa : p∈A) : B p ∨ M p ∨
      ∃ t∈E ∪ F, ∃ s, C t={s} ∧ ReflTransGen R p s := by
    obtain ⟨ps,pbig,p5,pnon,above,_⟩ := data p pa
    let V := S.filter (fun z => ReflTransGen R p z)
    have vp : p∈V := mem_filter.mpr ⟨ps,ReflTransGen.refl⟩
    let s := V.max' ⟨p,vp⟩
    have vs : s∈V := max'_mem _ _
    obtain ⟨ss,path⟩ := mem_filter.mp vs
    have inv {v : ℕ} (walk : ReflTransGen R p v) : p≤v ∧ 5<v ∧ v%5=3 ∧ ¬v∣2^a+1 := by
      induction walk with
      | refl => exact ⟨le_rfl,pbig,p5,pnon⟩
      | tail _ edge ih =>
        have keep := advance edge ih.2.1 ih.2.2.1
        exact ⟨ih.1.trans edge.2.1.le,ih.2.1.trans edge.2.1,keep.1,keep.2.2 a⟩
    obtain ⟨psle,sbig,s5,snon⟩ := inv path
    rcases trace_vertex rp ss shape bal snon with fixed | ⟨t,ts,lt,hit⟩
    · exact ((not_lt_of_ge (Nat.le_of_dvd σpos fixed)) (above.trans_le psle)).elim
    have cin : s∈C t := mem_filter.mpr ⟨ss,s5,hit⟩
    by_cases many : 2 ≤ (C t).card
    · exact Or.inl ⟨s,t,path,ts,lt,cin,many⟩
    have single : C t={s} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr cin)
      (by rw [card_singleton]; omega)).symm
    by_cases bad : t∈E ∪ F
    · exact Or.inr (Or.inr ⟨t,bad,s,single,path⟩)
    have regular : t∉E := fun h => bad (mem_union_left _ h)
    have noF : t∉F := fun h => bad (mem_union_right _ h)
    have rg := regular_factors hc hu hp ts bal (fun h => regular (mem_filter.mpr ⟨ts,h⟩))
    have ⟨prod,_,odd⟩ := interior_regular_shape rg.1 (fun r hr => ⟨(rg.2 r hr).2.2,(rg.2 r hr).2.1⟩)
    have non : (d t/s)%5≠1 := by
      intro neutral
      have further : R s t := ⟨ts,lt,single,neutral,odd⟩
      have vt : t∈V := mem_filter.mpr ⟨ts,path.tail further⟩
      exact (not_lt_of_ge (le_max' V t vt)) lt
    have pos : d t≠0 := (Nat.ordCompl_pos 2 (by omega : 1+t≠0)).ne'
    have sd := Nat.dvd_ordCompl_of_dvd_not_dvd hit (oddS ss)
    have sP : s∈(d t).primeFactors := Nat.mem_primeFactors.mpr ⟨(rp s ss).1,sd,pos⟩
    have divshift {r : ℕ} (hr : r∈(d t).primeFactors) : r∣1+t :=
      (Nat.dvd_of_mem_primeFactors hr).trans (Nat.ordCompl_dvd _ _)
    have no4 (r : ℕ) (hr : r∈(d t).primeFactors) : r%5≠4 := by
      intro four
      exact noF (mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨(rg.2 r hr).1,four⟩,mem_filter.mpr ⟨ts,divshift hr⟩⟩)
    have no0 (r : ℕ) (hr : r∈(d t).primeFactors) : r%5≠0 := by
      intro zero
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) (Nat.prime_of_mem_primeFactors hr)).mp
        (Nat.dvd_of_mod_eq_zero zero)
      have mod3 := (rg.2 r hr).2.1
      omega
    have uniq (r : ℕ) (hr : r∈(d t).primeFactors) (res : r%5=3) : r=s := by
      have m : r∈C t := mem_filter.mpr ⟨(rg.2 r hr).1,res,divshift hr⟩
      simpa only [single,mem_singleton] using m
    obtain ⟨r,hr,ne,res⟩ := other_residue sP (by omega) prod non no0 no4 uniq
    have cp := (Nat.coprime_primes (rp s ss).1 (Nat.prime_of_mem_primeFactors hr)).mpr ne.symm
    have pair := cp.mul_dvd_of_dvd_of_dvd sd (Nat.dvd_of_mem_primeFactors hr)
    exact Or.inr (Or.inl ⟨s,t,path,ts,regular,lt,single,non,no4,r,(rg.2 r hr).1,(rg.2 r hr).2.1,res,pair⟩)
  have bound := count_exits (B:=B) (M:=M) (F:=E ∪ F) pred start exits
  have size := (card_union_le E F).trans (Nat.add_le_add ecost thin)
  exact bound.trans (Nat.add_le_add_left size _)

end OMA.MersenneSharedShift

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H2_R1

open Finset Relation
open scoped Classical

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ r∈c.primeFactors, 2≤c.factorization r) →
    ∃ h K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let σ := ∏ v∈c.primeFactors,(1+v^c.factorization v)
    let u := ∏ v∈b.primeFactors,(1+v^b.factorization v)
    let d := fun v => ordCompl[2] (1+v)
    let j := fun v : ℕ => (1+v).factorization 2
    let E := S.filter (fun v => v%3≠1 ∨ ∃ r∈(1+v).primeFactors, r≠2 ∧ (r∉S ∨ r%3≠1))
    let up := fun A : Finset ℕ => A.biUnion (fun r => S.filter (fun v => r∣1+v))
    let N := (range (h+1)).biUnion (fun i => up^[i] E)
    let X := S.filter (fun p => ¬p∣2^a+1 ∧ ¬p∣σ ∧ ∃ t∈S, p<t ∧ p∣1+t)
    5≤a → 4≤S.card → S⊆Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p∣b) →
    u*(∏ p∈S,(1+p))=(2*b)*(∏ p∈S,p) →
    let A := (X.filter (fun p => σ<p ∧ p∉N ∧ p%3=1 ∧ Odd (j p) ∧ ∃ q∈S, 3<q ∧ d q=1 ∧ q∣1+p ∧ d p=q ∧
      let m := j q
      let e := j p
      1+q=2^m ∧ m.Prime ∧ Odd m ∧ Nat.Coprime e (m-1) ∧ ¬IsSquare ((2:ℕ)^e+1) ∧ e≠3 ∧
      1+p+2^e=2^(e+m) ∧ IsSquare (1+p+2^e) ∧ m%4=3 ∧ p%5=3 ∧ e%4=1 ∧
      let U := fun r t : ℕ => t∈S ∧ r<t ∧ r∣d t ∧ (d t/r)%5=1 ∧ Odd (j t)
      ∃ s∈S, Relation.ReflTransGen U p s ∧ p ≤ s ∧ s%5=3 ∧ ¬s∣2^a+1 ∧
        ∃ t∈S, s<t ∧ s∣1+t ∧ ((d t/s)%5≠1 ∨ Even (j t))))
    let C := fun t : ℕ => S.filter (fun r => r%5=3 ∧ r∣1+t)
    let R := fun r t : ℕ => t∈S ∧ r<t ∧ C t={r} ∧ (d t/r)%5=1 ∧ Odd (j t)
    let B := fun p : ℕ => ∃ s t : ℕ, ReflTransGen R p s ∧ t∈S ∧ s<t ∧ s∈C t ∧ 2≤(C t).card
    (A.filter B).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ r∈c.primeFactors, 2≤c.factorization r) →
    ∃ h K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let σ := ∏ v∈c.primeFactors,(1+v^c.factorization v)
    let u := ∏ v∈b.primeFactors,(1+v^b.factorization v)
    let d := fun v => ordCompl[2] (1+v)
    let j := fun v : ℕ => (1+v).factorization 2
    let E := S.filter (fun v => v%3≠1 ∨ ∃ r∈(1+v).primeFactors, r≠2 ∧ (r∉S ∨ r%3≠1))
    let up := fun A : Finset ℕ => A.biUnion (fun r => S.filter (fun v => r∣1+v))
    let N := (range (h+1)).biUnion (fun i => up^[i] E)
    let X := S.filter (fun p => ¬p∣2^a+1 ∧ ¬p∣σ ∧ ∃ t∈S, p<t ∧ p∣1+t)
    5≤a → 4≤S.card → S⊆Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p∣b) →
    u*(∏ p∈S,(1+p))=(2*b)*(∏ p∈S,p) →
    let A := (X.filter (fun p => σ<p ∧ p∉N ∧ p%3=1 ∧ Odd (j p) ∧ ∃ q∈S, 3<q ∧ d q=1 ∧ q∣1+p ∧ d p=q ∧
      let m := j q
      let e := j p
      1+q=2^m ∧ m.Prime ∧ Odd m ∧ Nat.Coprime e (m-1) ∧ ¬IsSquare ((2:ℕ)^e+1) ∧ e≠3 ∧
      1+p+2^e=2^(e+m) ∧ IsSquare (1+p+2^e) ∧ m%4=3 ∧ p%5=3 ∧ e%4=1 ∧
      let U := fun r t : ℕ => t∈S ∧ r<t ∧ r∣d t ∧ (d t/r)%5=1 ∧ Odd (j t)
      ∃ s∈S, Relation.ReflTransGen U p s ∧ p ≤ s ∧ s%5=3 ∧ ¬s∣2^a+1 ∧
        ∃ t∈S, s<t ∧ s∣1+t ∧ ((d t/s)%5≠1 ∨ Even (j t))))
    let C := fun t : ℕ => S.filter (fun r => r%5=3 ∧ r∣1+t)
    let R := fun r t : ℕ => t∈S ∧ r<t ∧ C t={r} ∧ (d t/r)%5=1 ∧ Odd (j t)
    let M := fun p : ℕ => ∃ s t : ℕ, ReflTransGen R p s ∧ t∈S ∧ t∉E ∧ s<t ∧ C t={s} ∧
      (d t/s)%5≠1 ∧ (∀ w∈(d t).primeFactors,w%5≠4) ∧
      ∃ r∈S, r%3=1 ∧ r%5=2 ∧ s*r∣d t
    (A.filter M).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1.H2 := by
  classical
  intro hb hm c hc square
  obtain ⟨hbDepth,kb,hb⟩ := hb c hc square
  obtain ⟨hmDepth,km,hm⟩ := hm c hc square
  let H := max hbDepth hmDepth
  let cost := (∑ r∈c.primeFactors,c.factorization r)+2*(c.factorization 3+1)+2+(c.factorization 5+1)
  refine ⟨H,kb+km+cost,?_⟩
  intro a S b σ u d j E up NH X ha card inside hp bal
  let N := fun k : ℕ => (range (k+1)).biUnion (fun i => up^[i] E)
  let A := fun k : ℕ => (X.filter (fun p => σ<p ∧ p∉N k ∧ p%3=1 ∧ Odd (j p) ∧ ∃ q∈S, 3<q ∧ d q=1 ∧ q∣1+p ∧ d p=q ∧
      let m := j q
      let e := j p
      1+q=2^m ∧ m.Prime ∧ Odd m ∧ Nat.Coprime e (m-1) ∧ ¬IsSquare ((2:ℕ)^e+1) ∧ e≠3 ∧
      1+p+2^e=2^(e+m) ∧ IsSquare (1+p+2^e) ∧ m%4=3 ∧ p%5=3 ∧ e%4=1 ∧
      let U := fun r t : ℕ => t∈S ∧ r<t ∧ r∣d t ∧ (d t/r)%5=1 ∧ Odd (j t)
      ∃ s∈S, Relation.ReflTransGen U p s ∧ p ≤ s ∧ s%5=3 ∧ ¬s∣2^a+1 ∧
        ∃ t∈S, s<t ∧ s∣1+t ∧ ((d t/s)%5≠1 ∨ Even (j t))))
  let C := fun t : ℕ => S.filter (fun r => r%5=3 ∧ r∣1+t)
  let R := fun r t : ℕ => t∈S ∧ r<t ∧ C t={r} ∧ (d t/r)%5=1 ∧ Odd (j t)
  let B := fun p : ℕ => ∃ s t : ℕ, ReflTransGen R p s ∧ t∈S ∧ s<t ∧ s∈C t ∧ 2≤(C t).card
  let M := fun p : ℕ => ∃ s t : ℕ, ReflTransGen R p s ∧ t∈S ∧ t∉E ∧ s<t ∧ C t={s} ∧
    (d t/s)%5≠1 ∧ (∀ w∈(d t).primeFactors,w%5≠4) ∧
    ∃ r∈S, r%3=1 ∧ r%5=2 ∧ s*r∣d t
  change (A H).card ≤ kb+km+cost
  have shrink {x y : ℕ} (le : x≤y) : A y ⊆ A x := by
    intro p h
    obtain ⟨px,above,clean,rest⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨px,above,?_,rest⟩
    intro touched
    obtain ⟨i,hi,reach⟩ := mem_biUnion.mp touched
    exact clean (mem_biUnion.mpr ⟨i,mem_range.mpr ((mem_range.mp hi).trans_le (by omega)),reach⟩)
  have bsmall : ((A H).filter B).card ≤ kb := by
    have bbase : ((A hbDepth).filter B).card ≤ kb := hb a S ha card inside hp bal
    apply (card_le_card ?_).trans bbase
    intro p h
    obtain ⟨pa,hit⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨shrink (le_max_left ..) pa,hit⟩
  have msmall : ((A H).filter M).card ≤ km := by
    have mbase : ((A hmDepth).filter M).card ≤ km := hm a S ha card inside hp bal
    apply (card_le_card ?_).trans mbase
    intro p h
    obtain ⟨pa,hit⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨shrink (le_max_right ..) pa,hit⟩
  have data : ∀ p∈A H, p∈S ∧ 5<p ∧ p%5=3 ∧ ¬p∣2^a+1 ∧ σ<p ∧ ∃ q : ℕ, q.Prime ∧ q%5=2 ∧ d p=q := by
    intro p h
    obtain ⟨px,above,_,p3,_,q,qs,_,_,_,pure,more⟩ := mem_filter.mp h
    obtain ⟨form,_,_,_,_,_,_,_,m3,p5,_⟩ := more
    obtain ⟨ps,non,_⟩ := mem_filter.mp px
    have q5 := (OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1.interior_mersenne_five ((Nat.add_comm q 1).trans form)).2 m3
    exact ⟨ps,by omega,p5,non,above,q,(hp q qs).1,q5,pure⟩
  have σpos : 0<σ := prod_pos fun v _ => by omega
  have u0 : u≠0 := (prod_pos (fun v _ => by omega) : 0<u).ne'
  have base : u=(2^a+1)*σ :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.sigma_power_two_times (by omega) hc
  have bound := OMA.MersenneSharedShift.first_merger_bound hc.pos.ne' u0 σpos base hp
    (fun r hr => (mem_Icc.mp (inside hr)).1) bal data
  exact bound.trans (Nat.add_le_add_right (Nat.add_le_add bsmall msmall) _)

theorem converse (bound : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1.H2) : H1 ∧ H2 := by
  constructor <;> intro c hc square <;> obtain ⟨h,k,proof⟩ := bound c hc square <;> refine ⟨h,k,?_⟩
  all_goals
    intro a S b σ u d j E up N X ha card inside hp bal
    exact (card_le_card (filter_subset _ _)).trans (proof a S ha card inside hp bal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H2_R1
