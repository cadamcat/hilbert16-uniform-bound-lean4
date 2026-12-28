import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:546–553,611–631`.

Choose a slope-group gap. J.lattice gives integer numerators for nu,B,A_j,B_j. For low A_j outside the cluster, a=A_j-nu=n/D with n nonzero and abs(n)<=D*(nu+1); take d=natAbs n. The pole -(B_j-B)/a is an integer divided by d, so RealSafe gives RealGap. Bound d by the displayed natural ceiling plus1.
Constants: finite periods1/d,1<=d<=ceil(D*(nu+1))+1, uniform in tree and retained B. -/
theorem mixedRetained_realGap_of_lattice_safe {S : MixedSpec} (J : MixedSmallCostControl S) : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B,
    (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ (C : ℂ) (sigma : ℝ),
    MixedRetainedRealSafe S ν C sigma → MixedRetainedRealGap T ν B C sigma := by
  classical
  intro ν hν T B hG C sigma hSafe j hj hlow
  obtain ⟨g, hg⟩ := hG
  have hg' : mixedMainCost T.cost 0 g = ν ∧ (T.cost g).2 = B := by
    simpa [mixedSlopeGroup, mixedCollisionCluster] using hg
  have hjν : mixedMainCost T.cost 0 j ≠ ν := by
    simpa only [mixedCollisionCluster, Finset.mem_filter, Finset.mem_univ, true_and] using hj

  obtain ⟨aj, haj⟩ := (J.lattice T j).1
  obtain ⟨ag, hag⟩ := (J.lattice T g).1
  obtain ⟨bj, hbj⟩ := (J.lattice T j).2
  obtain ⟨bg, hbg⟩ := (J.lattice T g).2
  have hAjR : ((T.cost j).1 : ℝ) = (aj : ℝ) / (mixedRateDenominator S : ℝ) := by
    exact_mod_cast haj
  have hAgR : ((T.cost g).1 : ℝ) = (ag : ℝ) / (mixedRateDenominator S : ℝ) := by
    exact_mod_cast hag
  have hBjR : ((T.cost j).2 : ℝ) = (bj : ℝ) / (mixedRateDenominator S : ℝ) := by
    exact_mod_cast hbj
  have hBgR : ((T.cost g).2 : ℝ) = (bg : ℝ) / (mixedRateDenominator S : ℝ) := by
    exact_mod_cast hbg
  have hνR : ν = (ag : ℝ) / (mixedRateDenominator S : ℝ) := by
    rw [← hAgR]
    simpa [mixedMainCost] using hg'.1.symm
  have hBR : (B : ℝ) = (bg : ℝ) / (mixedRateDenominator S : ℝ) := by
    rw [← hBgR]
    exact_mod_cast hg'.2.symm

  let nA : ℤ := aj - ag
  let nB : ℤ := bj - bg
  have hDiff : mixedMainCost T.cost 0 j - ν = (nA : ℝ) / (mixedRateDenominator S : ℝ) := by
    rw [show mixedMainCost T.cost 0 j = ((T.cost j).1 : ℝ) by simp [mixedMainCost], hνR, hAjR]
    dsimp [nA]
    push_cast
    ring
  have hSlopeDiff : ((T.cost j).2 : ℝ) - (B : ℝ) = (nB : ℝ) / (mixedRateDenominator S : ℝ) := by
    rw [hBjR, hBR]
    dsimp [nB]
    push_cast
    ring

  have hnA : nA ≠ 0 := by
    intro hn
    have hnR : (nA : ℝ) = 0 := by exact_mod_cast hn
    have hzero : mixedMainCost T.cost 0 j - ν = 0 := by
      rw [hDiff, hnR]
      simp
    exact (sub_ne_zero.mpr hjν) hzero
  have hDpos : 0 < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast J.denominator_positive
  have hnAR : (nA : ℝ) ≠ 0 := by exact_mod_cast hnA

  let d : ℕ := nA.natAbs
  let z : ℤ := -(nB * nA.sign)
  have hdpos : 1 ≤ d := by
    dsimp [d]
    have : 0 < nA.natAbs := Int.natAbs_pos.mpr hnA
    omega
  have hdreal : (d : ℝ) = |(nA : ℝ)| := by
    simp [d, Nat.cast_natAbs, Int.cast_abs]
  have hdiffAbs : |(nA : ℝ)| / (mixedRateDenominator S : ℝ) =
      |mixedMainCost T.cost 0 j - ν| := by
    rw [hDiff, abs_div, abs_of_pos hDpos]
  have hnumBound : |(nA : ℝ)| ≤
      (mixedRateDenominator S : ℝ) * (ν + 1) := by
    have hmainNonneg := J.main_nonnegative T j
    have hgap : |mixedMainCost T.cost 0 j - ν| ≤ ν + 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hdiv : |(nA : ℝ)| / (mixedRateDenominator S : ℝ) ≤ ν + 1 := by
      rw [hdiffAbs]
      exact hgap
    simpa [mul_comm] using (div_le_iff₀ hDpos).mp hdiv
  have hdle : d ≤ mixedRetainedLatticeBound S ν := by
    dsimp [mixedRetainedLatticeBound]
    have hreal : (d : ℝ) ≤
        (⌈(mixedRateDenominator S : ℝ) * (ν + 1)⌉₊ : ℝ) := by
      rw [hdreal]
      exact hnumBound.trans (Nat.le_ceil _)
    have hnat : d ≤ ⌈(mixedRateDenominator S : ℝ) * (ν + 1)⌉₊ := by
      exact_mod_cast hreal
    omega

  have hratio :
      (((T.cost j).2 : ℝ) - (B : ℝ)) / (mixedMainCost T.cost 0 j - ν) =
        (nB : ℝ) / (nA : ℝ) := by
    rw [hSlopeDiff, hDiff]
    field_simp [ne_of_gt hDpos, hnAR]
  have hsign : (nA.sign : ℝ) * (nA : ℝ) = |(nA : ℝ)| := by
    exact_mod_cast Int.sign_mul_self_eq_abs nA
  have hsignNe : (nA.sign : ℝ) ≠ 0 := by
    intro hs
    have habsNe : |(nA : ℝ)| ≠ 0 := abs_ne_zero.mpr hnAR
    apply habsNe
    rw [← hsign, hs]
    simp
  have hratioLattice : (nB : ℝ) / (nA : ℝ) =
      ((nB * nA.sign : ℤ) : ℝ) / (d : ℝ) := by
    rw [hdreal, ← hsign]
    field_simp [hsignNe, hnAR]
    push_cast
    ring
  have htarget : C.re +
      (((T.cost j).2 : ℝ) - (B : ℝ)) / (mixedMainCost T.cost 0 j - ν) =
        C.re - (z : ℝ) / (d : ℝ) := by
    rw [hratio, hratioLattice]
    dsimp [z]
    push_cast
    ring
  rw [htarget]
  exact hSafe d hdpos hdle z

end Hilbert16.MixedLayers
