import FormalConjectures.ErdosProblems.«704»
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace OMA.R_Erdos704_erdos_704_parts_ii_R2

open Filter SimpleGraph Erdos704
open scoped Topology

private theorem missing_strip {n : ℕ} (f : Fin n → Fin (n+1)) :
    ∃ j, ∀ i, f i ≠ j := by
  by_contra! h
  have hs : Function.Surjective f := fun j => h j
  have hc := Fintype.card_le_of_surjective f hs
  simp at hc

private theorem fold_graph {n : ℕ}
    (bad : ℝ → Fin (n+1)) (w : Fin (n+1) → ℝ → ℝ)
    (range_ok : ∀ j t, bad t ≠ j → w j t ∈ Set.Icc 0 ((n : ℝ)+1))
    (same_diff : ∀ j x y, bad x ≠ j → bad y ≠ j → |x-y| ≤ 1 →
      w j x - w j y = x-y) :
    let G := unitDistanceGraph n
    let S : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Set.Icc 0 ((n : ℝ)+1)}
    ∀ k, (G.induce S).Colorable k → G.Colorable ((n+1)*k) := by
  classical
  dsimp only
  intro k hc
  let shift (x : EuclideanSpace ℝ (Fin n)) := Classical.choose (missing_strip (fun i => bad (x i)))
  have avoids (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : bad (x i) ≠ shift x :=
    Classical.choose_spec (missing_strip (fun i => bad (x i))) i
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Set.Icc 0 ((n : ℝ)+1)}
  let fold (x : EuclideanSpace ℝ (Fin n)) : S :=
    ⟨WithLp.toLp 2 (fun i => w (shift x) (x i)), fun i => range_ok _ _ (avoids x i)⟩
  let localColor := hc.some
  refine ⟨SimpleGraph.Coloring.mk (fun x => finProdFinEquiv (shift x, localColor (fold x))) ?_⟩
  intro x y hxy heq
  have hpair := finProdFinEquiv.injective heq
  have hs : shift x = shift y := congrArg Prod.fst hpair
  have h1 : dist x y = 1 := hxy
  have hvec : (fold x).val - (fold y).val = x-y := by
    apply PiLp.ext
    intro i
    change w (shift x) (x i) - w (shift y) (y i) = x i - y i
    rw [← hs]
    apply same_diff _ _ _ (avoids x i)
    · simpa only [hs] using avoids y i
    · have hd := PiLp.dist_apply_le x y i
      simpa only [Real.dist_eq, h1] using hd
  have hfold : ((unitDistanceGraph n).induce S).Adj (fold x) (fold y) := by
    change dist (fold x).val (fold y).val = 1
    rw [dist_eq_norm, hvec, ← dist_eq_norm, h1]
  exact (localColor.valid hfold) (congrArg Prod.snd hpair)

private theorem color_bounds {V : Type*} (G : SimpleGraph V) (S : Set V) (p : ℕ)
    (extend_color : ∀ k, (G.induce S).Colorable k → G.Colorable (p*k)) :
    (G.induce S).chromaticNumber.toNat ≤ G.chromaticNumber.toNat ∧
      G.chromaticNumber.toNat ≤ p*(G.induce S).chromaticNumber.toNat := by
  have hsub := SimpleGraph.chromaticNumber_mono_of_hom (SimpleGraph.Embedding.induce (G := G) S).toHom
  by_cases hf : (G.induce S).chromaticNumber = ⊤
  · have hg : G.chromaticNumber = ⊤ := top_unique (by simpa only [hf] using hsub)
    simp [hf, hg]
  · have h := extend_color _ (SimpleGraph.colorable_of_chromaticNumber_ne_top hf)
    have hg := SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_, h⟩
    exact ⟨ENat.toNat_le_toNat hsub hg, ENat.toNat_le_of_le_natCast h.chromaticNumber_le⟩

private theorem squeeze_colors (a b : ℕ → ℕ) (L : ℝ)
    (lo : ∀ n, a n ≤ b n) (hi : ∀ n, b n ≤ (n+1)*a n)
    (ha : Tendsto (fun n : ℕ => (a n : ℝ) ^ (1/(n : ℝ))) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (b n : ℝ) ^ (1/(n : ℝ))) atTop (𝓝 L) := by
  have hshift : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n : ℕ => ((n : ℝ)+1) ^ (1/(n : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, one_mul, add_neg_cancel_right] using
      (tendsto_rpow_div_mul_add 1 1 (-1) zero_ne_one).comp hshift
  have hu : Tendsto (fun n : ℕ => ((n : ℝ)+1) ^ (1/(n : ℝ)) *
        (a n : ℝ) ^ (1/(n : ℝ))) atTop (𝓝 L) := by
    simpa only [one_mul] using hp.mul ha
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ha hu
  · intro n
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast lo n) (by positivity)
  · intro n
    rw [← Real.mul_rpow (by positivity : 0 ≤ (n : ℝ)+1) (by positivity : 0 ≤ (a n : ℝ))]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hi n) (by positivity)

/-- Delete one unit strip per period for each palette. The remaining intervals
can be translated into a common bounded interval while preserving differences
between points at distance at most one. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ (bad : ℝ → Fin (n+1)) (w : Fin (n+1) → ℝ → ℝ),
    (∀ j t, bad t ≠ j → w j t ∈ Set.Icc 0 ((n : ℝ)+1)) ∧
    ∀ j x y, bad x ≠ j → bad y ≠ j → |x-y| ≤ 1 → w j x - w j y = x-y

/-- The remaining asymptotic question uses only the cube of side n+1. -/
def H2 : Prop :=
  ∃ L : ℝ, Tendsto (fun n : ℕ =>
    (((unitDistanceGraph n).induce {x | ∀ i, x i ∈ Set.Icc 0 ((n : ℝ)+1)}).chromaticNumber.toNat : ℝ)
      ^ (1/(n : ℝ))) atTop (𝓝 L)

theorem main : H1 → H2 → type_of% @Erdos704.erdos_704.parts.ii := by
  intro h1 h2
  obtain ⟨L, hL⟩ := h2
  refine ⟨L, ?_⟩
  have h (n : ℕ) :
      ((unitDistanceGraph n).induce {x | ∀ i, x i ∈ Set.Icc 0 ((n : ℝ)+1)}).chromaticNumber.toNat ≤
        (unitDistanceGraph n).chromaticNumber.toNat ∧
      (unitDistanceGraph n).chromaticNumber.toNat ≤ (n+1)*
        ((unitDistanceGraph n).induce {x | ∀ i, x i ∈ Set.Icc 0 ((n : ℝ)+1)}).chromaticNumber.toNat := by
    obtain ⟨bad, w, hr, hd⟩ := h1 n
    exact color_bounds (unitDistanceGraph n)
      {x | ∀ i, x i ∈ Set.Icc 0 ((n : ℝ)+1)} (n+1) (fold_graph bad w hr hd)
  exact squeeze_colors _ _ L (fun n => (h n).1) (fun n => (h n).2) hL

end OMA.R_Erdos704_erdos_704_parts_ii_R2
