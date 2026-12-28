import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketDesign.ProductTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# A remaining estimate of the additive prefix data
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Zero child retention before the outer leading node (`03-separation.tex:62–76`;
`07-regular.tex:449–451`): requires `additiveTree` to retain the exponent monoid
`supportPacketTree` rather than `pairedPacketTree` when the terminal array vanishes
on a nonzero central jet. -/
theorem additive_zero_mem_children_beforeLead (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) {sign : Bool} {j : Fin m}
    (hj : j < additiveOuterLeadNode hmodel G) {α : Space j.val}
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word)) sign ⟨j.castSucc, α⟩) :
    (0 : ℝ) ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children sign j α := by
  have hα : α = 0 := by
    by_cases hj0 : j.val = 0
    · rcases j with ⟨jv, hjv⟩
      simp only [Fin.val_mk] at hj0
      subst jv
      exact funext fun q => Fin.elim0 q
    · let p : Fin m := ⟨j.val - 1, by omega⟩
      have hpdepth : p.val + 1 = j.val := by
        dsimp [p]
        omega
      have hpj : p < j := Fin.lt_def.mpr (by omega)
      have hmem : α ⟨p.val, by omega⟩ ∈
          (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children sign p
            (fun i : Fin p.val => α ⟨i.val, by omega⟩) := by
        by_contra hnot
        exact hpres ⟨p, by simpa [Fin.val_castSucc] using hpdepth, hnot⟩
      have hzero := children_subset_zero_before_lead_local hmodel X G word
        (lt_trans hpj hj) (fun i : Fin p.val => α ⟨i.val, by omega⟩) hmem
      funext q
      by_cases hq : q.val < p.val
      · have hqzero := congrFun hzero.2 ⟨q.val, hq⟩
        simpa using hqzero
      · have hqval : q.val = p.val := by omega
        have hq' : q = (⟨p.val, by omega⟩ : Fin j.val) := Fin.ext hqval
        rw [hq']
        exact hzero.1
  have hgeom0 : (0 : Retest.FlagExponent m) ∈ additiveGeomShifts hmodel X G := by
    exact AddSubmonoid.zero_mem _
  have hshift0 : (0 : Retest.FlagExponent m) ∈
      (additivePrefixData_mk hmodel X G word).shifts := by
    change (0 : Retest.FlagExponent m) ∈ additivePrefixShifts hmodel X G word
    exact Or.inl hgeom0
  change (0 : ℝ) ∈ PacketDesign.supportNext
    (Function.support ((additiveATerminalArray X.terminal G word sign).coeff) ∪
      (additivePrefixData_mk hmodel X G word).shifts) j α
  rw [hα]
  refine ⟨0, ?_, ?_, ?_⟩
  · exact Or.inr (by simpa only [exponentOfCoordinates_zero] using hshift0)
  · funext i
    rfl
  · rfl

end Hilbert16.AdditiveA
