import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.PacketDesign.ProductTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Zero prefixes at the leading node
-/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private def exponentCoordinateHom : {q : ℕ} → Fin q → Retest.FlagExponent q →+ ℝ
  | 0, i => Fin.elim0 i
  | q + 1, i => Fin.cases
      { toFun := fun e => (ofLex e).1
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
      (fun j => (exponentCoordinateHom j).comp
        { toFun := fun e => (ofLex e).2
          map_zero' := rfl
          map_add' := fun _ _ => rfl }) i

private theorem exponentCoordinateHom_exponentCoordinates (i : Fin m) (e : Retest.FlagExponent m) :
    exponentCoordinateHom i e = exponentCoordinates m e i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
      | zero => rfl
      | succ i => exact ih i (ofLex e).2

private theorem exponentCoordinateHom_exponentOfCoordinates (i : Fin m) (ν : Space m) :
    exponentCoordinateHom i (exponentOfCoordinates m ν) = ν i := by
  rw [exponentCoordinateHom_exponentCoordinates]
  exact congrFun (exponentCoordinates_ofCoordinates m ν) i

/-- A present label at the leading node has a zero prefix: every exponent of the support and of the
monoid vanishes before the leading node, and the prefix entries lie before the band. -/
theorem prefix_zero (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (harray : array = X.array) (t : TransitionRequest m) (hj : t.band = mixedLeadNode A)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩) :
    t.prefixValues = 0 := by
  classical
  have hmonoid_before : ∀ e ∈ X.monoid, ∀ l : Fin m, l < mixedLeadNode A →
      exponentCoordinateHom l e = 0 := by
    intro e he l hl
    change e ∈ AddSubmonoid.closure _ at he
    induction he using AddSubmonoid.closure_induction with
    | mem e he =>
        rcases he with ⟨ν, hν, hnonneg, s, rfl⟩
        rw [exponentCoordinateHom_exponentOfCoordinates]
        exact X.exponent_before ν hnonneg s l hl
    | zero => simp
    | add e₁ e₂ he₁ he₂ h₁ h₂ => simp [h₁, h₂]
  have hexponent_before : ∀ ν : Space m,
      exponentOfCoordinates m ν ∈ Function.support ((array t.sign).coeff) ∪ X.monoid →
      ∀ l : Fin m, l < mixedLeadNode A → ν l = 0 := by
    intro ν hν l hl
    have hcoord : exponentCoordinateHom l (exponentOfCoordinates m ν) = 0 := by
      have hν' : exponentOfCoordinates m ν ∈ Function.support ((array t.sign).coeff) ∨
          exponentOfCoordinates m ν ∈ X.monoid := by
        simpa only [Set.mem_union] using hν
      rcases hν' with hs | hm
      · have hcoeff : ((array t.sign).coeff (exponentOfCoordinates m ν)) ≠ 0 := by
          simpa only [Function.mem_support] using hs
        have hcoeff' : (X.array t.sign).coeff (exponentOfCoordinates m ν) ≠ 0 := by
          simpa only [harray] using hcoeff
        have hbefore := X.array_before t.sign ν hcoeff' l hl
        rw [exponentCoordinateHom_exponentOfCoordinates]
        exact hbefore
      · exact hmonoid_before _ hm l hl
    rw [exponentCoordinateHom_exponentOfCoordinates] at hcoord
    exact hcoord
  by_cases hband0 : t.band.val = 0
  · apply funext
    intro i
    exact (Fin.elim0 (show Fin 0 from by simpa [hband0] using i))
  · have hbandval : t.band.val = (mixedLeadNode A).val := congrArg Fin.val hj
    let j : Fin m := ⟨t.band.val - 1, by have := t.band.isLt; omega⟩
    have hjlt : j.val < t.band.val := by dsimp [j]; omega
    have hj_succ : j.val + 1 = t.band.val := by dsimp [j]; omega
    have hjlead : j < mixedLeadNode A := by
      apply Fin.lt_iff_val_lt_val.mpr
      dsimp [j]
      omega
    let α : Space j.val := fun i => t.prefixValues ⟨i.val, lt_trans i.isLt hjlt⟩
    have hlast : t.prefixValues ⟨j.val, hjlt⟩ ∈ (X.jet array).tree.children t.sign j α := by
      by_contra hnot
      apply hpres
      refine ⟨j, ?_, ?_⟩
      · simpa using hj_succ
      · simpa [j, α] using hnot
    change t.prefixValues ⟨j.val, hjlt⟩ ∈
      PacketDesign.supportNext (Function.support ((array t.sign).coeff) ∪ X.monoid) j α at hlast
    rcases hlast with ⟨ν, hν, hpref, hνlast⟩
    have hνbefore : ∀ l : Fin m, l < mixedLeadNode A → ν l = 0 := by
      intro l hl
      exact hexponent_before ν hν l hl
    apply funext
    intro i
    by_cases hi : i.val = j.val
    · have hij : i = ⟨j.val, hjlt⟩ := Fin.ext hi
      rw [hij]
      calc
        t.prefixValues ⟨j.val, hjlt⟩ = ν j := hνlast.symm
        _ = 0 := hνbefore j hjlead
    · have hij : i.val < j.val := by
        have hi' := i.isLt
        omega
      have hprefi := congrFun hpref ⟨i.val, hij⟩
      have hνi : ν ⟨i.val, lt_trans i.isLt t.band.isLt⟩ = t.prefixValues i := by
        simpa [PacketLabel.takePrefix, α] using hprefi
      rw [← hνi]
      have hiLead : (⟨i.val, lt_trans i.isLt t.band.isLt⟩ : Fin m) < mixedLeadNode A := by
        apply Fin.lt_iff_val_lt_val.mpr
        show i.val < (mixedLeadNode A).val
        omega
      exact hνbefore ⟨i.val, lt_trans i.isLt t.band.isLt⟩ hiLead

end Hilbert16.MixedLayers.ChargeLeadTransition
