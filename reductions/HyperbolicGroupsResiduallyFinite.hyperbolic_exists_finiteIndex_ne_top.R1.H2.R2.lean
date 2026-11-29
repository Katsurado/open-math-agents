import OMAReductions.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R1
import Mathlib

namespace OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R1_H2_R2

open scoped Classical
open Monoid

/-- Linear words in distinct free factors. Two common factor tags determine
the word. The conclusions concern only reduced words in a free product. -/
def H1 : Prop := ∀ (A V R : Type) [Group A] [Fintype V] [Fintype R] [DecidableEq R]
    (tag : R → Fin 32 → V) (letter : R → Fin 32 → A),
    (∀ r, Function.Injective (tag r)) →
    (∀ r s j k u v, j ≠ k → tag r j = tag s u → tag r k = tag s v → r = s) →
    (∀ r j, letter r j ≠ 1) →
    let e (v : V) : A →* CoprodI (fun _ : V => A) := CoprodI.of (i := v)
    let h := FreeGroup.lift (fun r => (List.ofFn fun j => e (tag r j) (letter r j)).prod)
    Function.Injective h ∧
      (∀ g x, g ∉ h.range → x ∈ h.range → g*x*g⁻¹ ∈ h.range → x = 1) ∧
      ∀ (w : FreeGroup R) (l : List (V × A)),
        (l.map (fun z => e z.1 z.2)).prod = h w → w.toWord.length ≤ l.length

/-- A finite free product of hyperbolic groups may be doubled along a
malnormal free subgroup undistorted in the relative syllable length. -/
def H2 : Prop := ∀ (A V R : Type) [Group A] [Group.IsHyperbolic A]
    [Fintype V] [Fintype R] [DecidableEq R] (σ : R ≃ R)
    (h : FreeGroup R →* CoprodI (fun _ : V => A)),
    Function.Injective h →
    (∀ g x, g ∉ h.range → x ∈ h.range → g*x*g⁻¹ ∈ h.range → x = 1) →
    (∀ (w : FreeGroup R) (l : List (V × A)),
      (l.map (fun z => CoprodI.of (M := fun _ : V => A) (i := z.1) z.2)).prod = h w →
      w.toWord.length ≤ l.length) →
    let φ : Bool → FreeGroup R →* CoprodI (fun _ : V => A) :=
      fun b => if b then h.comp (FreeGroup.map σ) else h
    Group.IsHyperbolic (PushoutI (G := fun _ : Bool => CoprodI (fun _ : V => A)) φ)

-- Affine rigidity and cast injectivity are from the merged sparse presentation R2.
/-- Two common points determine the slope parameters and the distinguished starting point. -/
lemma line_rigidity {K : Type} [Field K] (x y : K × K × K) (i l t u v w : K)
    (hne : t ≠ u)
    (h₁ : (x.1 + t, x.2.1 + x.1 * t, x.2.2 + i * t) = (y.1 + v, y.2.1 + y.1 * v, y.2.2 + l * v))
    (h₂ : (x.1 + u, x.2.1 + x.1 * u, x.2.2 + i * u) = (y.1 + w, y.2.1 + y.1 * w, y.2.2 + l * w)) :
    x = y ∧ i = l := by
  rcases x with ⟨a, b, c⟩
  rcases y with ⟨d, e, f⟩
  obtain ⟨h₁a, h₁b, h₁c⟩ := Prod.mk.inj h₁ |>.imp_right Prod.mk.inj
  obtain ⟨h₂a, h₂b, h₂c⟩ := Prod.mk.inj h₂ |>.imp_right Prod.mk.inj
  dsimp at *
  have had : (a - d) * (t - u) = 0 := by linear_combination h₁b - h₂b - d * (h₁a - h₂a)
  have hil : (i - l) * (t - u) = 0 := by linear_combination h₁c - h₂c - l * (h₁a - h₂a)
  obtain rfl : a = d := sub_eq_zero.mp ((mul_eq_zero.mp had).resolve_right (sub_ne_zero.mpr hne))
  obtain rfl : i = l := sub_eq_zero.mp ((mul_eq_zero.mp hil).resolve_right (sub_ne_zero.mpr hne))
  obtain rfl : t = v := add_left_cancel h₁a
  exact ⟨by rw [add_right_cancel h₁b, add_right_cancel h₁c], rfl⟩

lemma cast_injective {p n : ℕ} (hn : n ≤ p) :
    Function.Injective (fun j : Fin n => (j.val : ZMod p)) := by
  intro j k h
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt (j.isLt.trans_le hn),
    ZMod.val_natCast_of_lt (k.isLt.trans_le hn)] using congrArg ZMod.val h

theorem main : H1 → H2 →
    OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R1.H2 := by
  classical
  intro sparse combine A _ _ a ha
  obtain ⟨n, P, _, _⟩ := Group.IsHyperbolic.exists_isHyperbolicWith A
  let D := {i : Fin n // P.val i ≠ 1}
  let code := Fintype.equivFin (D ⊕ D)
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (max (Fintype.card (D ⊕ D)) 32)
  letI : Fact p.Prime := ⟨prime⟩
  have hc : Fintype.card (D ⊕ D) ≤ p := (le_max_left ..).trans hp
  have h32 : 32 ≤ p := (le_max_right ..).trans hp
  let V := ZMod p × ZMod p × ZMod p
  let R := V × (D ⊕ D)
  let σ : R ≃ R := Equiv.prodCongr (Equiv.refl V) (Equiv.sumComm D D)
  let tag (r : R) (j : Fin 32) : V :=
    let x := r.1
    let t : ZMod p := j.val
    (x.1+t, x.2.1+x.1*t, x.2.2+((code r.2).val : ZMod p)*t)
  let first : D ⊕ D → A := Sum.elim (fun i => P.val i.val) (fun _ => a)
  let letter (r : R) : Fin 32 → A := Fin.cases (first r.2) (fun _ => a)
  have injects (r : R) : Function.Injective (tag r) := by
    intro j k eq
    exact cast_injective h32 (add_left_cancel (congrArg Prod.fst eq))
  have meet (r s : R) (j k u v : Fin 32) (ne : j ≠ k)
      (eq₁ : tag r j = tag s u) (eq₂ : tag r k = tag s v) : r = s := by
    obtain ⟨hx,hi⟩ := line_rigidity r.1 s.1 ((code r.2).val : ZMod p)
      ((code s.2).val : ZMod p) j.val k.val u.val v.val
      (fun eq => ne (cast_injective h32 eq)) eq₁ eq₂
    exact Prod.ext hx (code.injective (cast_injective hc hi))
  have nonunit (r : R) (j : Fin 32) : letter r j ≠ 1 := by
    cases j using Fin.cases with
    | zero =>
      change first r.2 ≠ 1
      cases r.2 with
      | inl i => exact i.property
      | inr i => exact ha
    | succ j => exact ha
  let C := CoprodI (fun _ : V => A)
  let e (v : V) : A →* C := CoprodI.of (i := v)
  let h : FreeGroup R →* C :=
    FreeGroup.lift (fun r => (List.ofFn fun j => e (tag r j) (letter r j)).prod)
  obtain ⟨inj,mal,length⟩ := sparse A V R tag letter injects meet nonunit
  let φ : Bool → FreeGroup R →* C := fun b => if b then h.comp (FreeGroup.map σ) else h
  let K := PushoutI (G := fun _ : Bool => C) φ
  have hyp : Group.IsHyperbolic K := combine A V R σ h inj mal length
  have sm : Function.Injective (FreeGroup.map (σ : R → R)) := by
    apply Function.LeftInverse.injective (g := FreeGroup.map (σ.symm : R → R))
    intro w
    rw [FreeGroup.map.comp]
    simpa [Function.comp_def] using FreeGroup.map.id w
  have injφ (b : Bool) : Function.Injective (φ b) := by
    cases b
    · exact inj
    · exact inj.comp sm
  let side (b : Bool) : C →* K := PushoutI.of (φ := φ) b
  let v₀ : V := (0,0,0)
  have ie : Function.Injective (e v₀) := CoprodI.of_injective v₀
  have ik : Function.Injective (side false) := PushoutI.of_injective (G := fun _ : Bool => C) injφ false
  have nt : Nontrivial K :=
    ⟨⟨side false (e v₀ a), side false (e v₀ 1), (ik.comp ie).ne ha⟩⟩
  let H := Subgroup.normalClosure {x : K | ∃ f : A →* K, f a = x}
  let π := QuotientGroup.mk' H
  let ψ (b : Bool) := π.comp (side b)
  have kills (b : Bool) (v : V) : ψ b (e v a) = 1 := by
    change QuotientGroup.mk' H ((side b) (e v a)) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Subgroup.subset_normalClosure ⟨(side b).comp (e v),rfl⟩
  have image (b : Bool) (r : R) :
      ψ b (h (FreeGroup.of r)) = ψ b (e r.1 (first r.2)) := by
    change ψ b (FreeGroup.lift _ (FreeGroup.of r)) = _
    rw [FreeGroup.lift_apply_of, List.ofFn_succ, List.prod_cons, map_mul, map_list_prod]
    have tail : (List.map (ψ b) (List.ofFn fun j : Fin 31 =>
        e (tag r j.succ) (letter r j.succ))).prod = 1 := by
      apply List.prod_eq_one
      intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
      exact kills b (tag r j.succ)
    rw [tail,mul_one]
    simp [tag,letter]
  have glued (r : R) :
      ψ false (h (FreeGroup.of r)) = ψ true (h (FreeGroup.of (σ r))) := by
    have eq := (PushoutI.of_apply_eq_base (G := fun _ : Bool => C) φ false (FreeGroup.of r)).trans
      (PushoutI.of_apply_eq_base (G := fun _ : Bool => C) φ true (FreeGroup.of r)).symm
    exact congrArg π eq
  have trivial (b : Bool) (v : V) : (ψ b).comp (e v) = 1 := by
    apply P.hom_ext
    intro i
    by_cases hi : P.val i = 1
    · simp [hi]
    let d : D := ⟨i,hi⟩
    cases b
    · have eq := glued (v, Sum.inl d)
      rw [image,image] at eq
      exact eq.trans (kills true v)
    · have eq := glued (v, Sum.inr d)
      rw [image,image] at eq
      exact eq.symm.trans (kills false v)
  have vertex (b : Bool) (c : C) : ψ b c = 1 := by
    induction c using CoprodI.induction_on with
    | one => exact map_one _
    | of i x => exact DFunLike.congr_fun (trivial b i) x
    | mul x y hx hy => rw [map_mul,hx,hy,one_mul]
  have allK (x : K) : π x = 1 := by
    refine PushoutI.induction_on x vertex ?_ ?_
    · intro w
      rw [← PushoutI.of_apply_eq_base φ false w]
      exact vertex false _
    · intro x y hx hy
      rw [map_mul,hx,hy,one_mul]
  refine ⟨K,inferInstance,hyp,nt,top_unique ?_⟩
  intro x _
  exact (QuotientGroup.eq_one_iff x).mp (allK x)

end OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R1_H2_R2
