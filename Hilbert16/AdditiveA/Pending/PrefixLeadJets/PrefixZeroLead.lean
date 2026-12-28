import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Present prefixes up to the outer leading node are zero -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A present label at a band `j` up to the outer leading node has the zero prefix: every child
before the outer leading node is `0`.

Proof sketch: if `j.val = 0`, `α : Space 0` (`funext`, `Fin.elim0`). Otherwise
`¬ labelAbsent_local …` (`ChargeChart.lean:1166`) at `j' := ⟨j.val - 1, _⟩` with
`j'.val + 1 = j.val` gives `α ⟨j.val - 1, _⟩ ∈ children sign j' (fun u => α ⟨u.val, _⟩)` (`not_exists`,
`not_not`); `j' < additiveOuterLeadNode hmodel G` (`hji`), so `children_subset_zero_before_lead_local`
(`PrefixValues.lean:3650`) gives that entry `= 0` and the shorter prefix `= 0`; combine by `funext`
on `u : Fin j.val` (`u.val < j.val - 1` or `u.val = j.val - 1`). Source: `03-separation.tex:62–76`. -/
theorem lead_prefixValues_eq_zero (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) {j : Fin m} (hji : j ≤ additiveOuterLeadNode hmodel G) (α : Space j.val)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      sign ⟨j.castSucc, α⟩) :
    α = 0 := by
  funext u
  show α u = 0
  have hu : u.val < j.val := u.isLt
  obtain ⟨c, hc⟩ : ∃ c : Fin m, c.val + 1 = j.val :=
    ⟨⟨j.val - 1, by have := j.isLt; omega⟩, by show j.val - 1 + 1 = j.val; omega⟩
  -- the last entry is present, so the entry before it is a child of its prefix
  have hlast : α ⟨c.val, by omega⟩ ∈
      (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children sign c
        (fun i : Fin c.val => α ⟨i.val, by omega⟩) := by
    by_contra hnot
    exact hpres (by unfold labelAbsent_local; exact ⟨c, hc, hnot⟩)
  have hcj : c < additiveOuterLeadNode hmodel G :=
    lt_of_lt_of_le (Fin.lt_def.mpr (by omega)) hji
  obtain ⟨h0, hpre⟩ := children_subset_zero_before_lead_local hmodel X G word hcj
    (fun i : Fin c.val => α ⟨i.val, by omega⟩) hlast
  rcases Nat.lt_or_ge u.val c.val with hlt | hge
  · exact congrFun hpre ⟨u.val, hlt⟩
  · have hueq : u = ⟨c.val, by omega⟩ := Fin.ext (by show u.val = c.val; omega)
    rw [hueq]
    exact h0

end Hilbert16.AdditiveA
