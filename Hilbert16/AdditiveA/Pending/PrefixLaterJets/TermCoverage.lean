import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Retained children of the prefactor terms -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The recursive exponent encoding is additive: its inverse, the coordinate reading, is additive. -/
private theorem exponentOfCoordinates_add_coord (x y : Space m) :
    exponentOfCoordinates m (x + y) = exponentOfCoordinates m x + exponentOfCoordinates m y := by
  apply (exponentCoordinateEquiv m).symm.injective
  funext i
  change exponentCoordinates m (exponentOfCoordinates m (x + y)) i =
    exponentCoordinates m (exponentOfCoordinates m x + exponentOfCoordinates m y) i
  rw [exponentCoordinates_ofCoordinates, exponentCoordinates_add_local,
    exponentCoordinates_ofCoordinates, exponentCoordinates_ofCoordinates]
  rfl

/-- The recursive exponent encoding is additive on finite sums with natural multiples. -/
private theorem exponentOfCoordinates_add_sum_nsmul {ι : Type} (s : Finset ι) (β : ι → ℕ)
    (E : ι → Space m) (ν : Space m) :
    exponentOfCoordinates m (ν + ∑ i ∈ s, β i • E i) =
      exponentOfCoordinates m ν + ∑ i ∈ s, β i • exponentOfCoordinates m (E i) := by
  obtain ⟨h, hh⟩ : ∃ h : Space m →+ Retest.FlagExponent m, ∀ x, h x = exponentOfCoordinates m x :=
    ⟨AddMonoidHom.mk' (exponentOfCoordinates m) (fun x y => exponentOfCoordinates_add_coord x y),
      fun _ => rfl⟩
  simp only [← hh, map_add, map_sum, map_nsmul]

/-- Every child exponent reached by a prefactor term of the parent at band `j` below the cutoff is a
retained child of the truncation: the exponent `ν + Σ_t β_t ν_t` lies in the retained shifts and has the
parent's prefix.

Proof sketch: let `tr := plan.truncation t ht`; by `tr.exact_terms` it suffices that `a + ν_j < cut`
(from `ha`) and `a + ν_j ∈ (additiveTree …).children t.sign t.band t.prefixValues`. The tree is
`supportPacketTree` (`ChargeChart.lean:1384`, `OneRateLayers/FlagAtlas.lean:47`), children
`PacketDesign.supportNext (support ∪ shifts) j α` (`PacketDesign/ProductTree.lean:22`): exhibit
`μ := ν + Σ_t (β t : ℝ) • P.exponent t`. `exponentOfCoordinates m μ ∈ additivePrefixShifts` (right summand
`additivePrefactorShifts + additiveGeomShifts`: `hν` and the submonoid closure, `exponentOfCoordinates`
additive, `exponentCoordinates_add_local`/`exponentOfCoordinates_add`-type lemmas in `PrefixValues.lean`), so it
is in `(additivePrefixData_mk …).shifts`; `PacketLabel.takePrefix μ j = α` from the matching equations at
the coordinates `< j` (`hβ.2`, `Fin.snoc_castSucc`) and `restrictSpacePrefix`; `μ_j = ν_j + a` from the
equation at `j` (`Fin.snoc_last`). Source: `03-separation.tex:62–76`; `06-additive.tex:1420–1430`. -/
theorem prefactor_term_coverage (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions)
    (ν : Space m) (hν : exponentOfCoordinates m ν ∈ additivePrefactorShifts hmodel X G word)
    (a : ℝ) (ha : a < ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation
      t ht).cutoff - ν t.band)
    (hβ : ∃ β, (additiveGeomPresentation hmodel X G).Matches (t.band.val + 1) t.band.isLt
      (Fin.snoc (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le ν) a) β) :
    a + ν t.band ∈ ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation
      t ht).terms := by
  obtain ⟨β, hβ⟩ := hβ
  obtain ⟨-, hβe⟩ := hβ
  obtain ⟨μ, hμ⟩ : ∃ μ : Space m, ∀ i,
      μ i = ν i + ∑ s, (β s : ℝ) * additiveGeomExponent hmodel X G s i :=
    ⟨fun i => ν i + ∑ s, (β s : ℝ) * additiveGeomExponent hmodel X G s i, fun i => rfl⟩
  have hμeq : μ = ν + ∑ s, β s • additiveGeomExponent hmodel X G s := by
    funext i
    rw [hμ i]
    simp [Finset.sum_apply, nsmul_eq_mul]
  have hμS : exponentOfCoordinates m μ ∈ additivePrefixShifts hmodel X G word := by
    rw [hμeq, exponentOfCoordinates_add_sum_nsmul]
    unfold additivePrefixShifts
    refine Or.inr (Set.mem_add.mpr ⟨_, hν, _, ?_, rfl⟩)
    unfold additiveGeomShifts
    exact AddSubmonoid.sum_mem _ fun s _ =>
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self s)) _
  have hlt : a + ν t.band <
      ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation
        t ht).cutoff := by
    linarith
  have hchild : a + ν t.band ∈
      (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children
        t.sign t.band t.prefixValues := by
    refine ⟨μ, Or.inr hμS, ?_, ?_⟩
    · funext i
      have h1 : ∑ s, (β s : ℝ) * additiveGeomExponent hmodel X G s
            ⟨i.val, lt_trans i.isLt t.band.isLt⟩ =
          t.prefixValues i - ν ⟨i.val, lt_trans i.isLt t.band.isLt⟩ := by
        have h := hβe i.castSucc
        rw [Fin.snoc_castSucc] at h
        exact h
      show μ ⟨i.val, lt_trans i.isLt t.band.isLt⟩ = t.prefixValues i
      rw [hμ]
      linear_combination h1
    · have h2 : ∑ s, (β s : ℝ) * additiveGeomExponent hmodel X G s t.band = a := by
        have h := hβe (Fin.last t.band.val)
        rw [Fin.snoc_last] at h
        exact h
      rw [hμ t.band]
      linear_combination h2
  exact (((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation
    t ht).exact_terms _).mpr ⟨hchild, hlt⟩

end Hilbert16.AdditiveA
