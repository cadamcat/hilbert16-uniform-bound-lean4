import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotExponent
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem fastExponentOfCoordinates_add (x y : Space m) :
    exponentOfCoordinates m (x + y) =
      exponentOfCoordinates m x + exponentOfCoordinates m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have htail : Fin.tail (x + y) = Fin.tail x + Fin.tail y := by
        ext i
        rfl
      change toLex ((x + y) 0, exponentOfCoordinates m (Fin.tail (x + y))) =
        toLex (x 0, exponentOfCoordinates m (Fin.tail x)) +
          toLex (y 0, exponentOfCoordinates m (Fin.tail y))
      rw [Pi.add_apply, htail, ih]
      rfl

private theorem fastExponentOfCoordinates_nsmul (q : ℕ) (x : Space m) :
    exponentOfCoordinates m (q • x) = q • exponentOfCoordinates m x := by
  induction q with
  | zero => simp [exponentOfCoordinates_zero]
  | succ q ih =>
      calc
        exponentOfCoordinates m (Nat.succ q • x) =
            exponentOfCoordinates m (q • x + x) := by rw [succ_nsmul]
        _ = exponentOfCoordinates m (q • x) + exponentOfCoordinates m x :=
          fastExponentOfCoordinates_add _ _
        _ = q • exponentOfCoordinates m x + exponentOfCoordinates m x := by rw [ih]
        _ = Nat.succ q • exponentOfCoordinates m x := by rw [← succ_nsmul]

/-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
theorem fastPreChart_monoid_finite {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) :
    Retest.PrefixLeftFinite
      (SetLike.coe
        (AddSubmonoid.closure
          {e : Retest.FlagExponent m |
            ∃ ν ∈ fastChargeSet,
              ∃ (hν : 0 ≤ ν) (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count),
                e = exponentOfCoordinates m ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t)})) := by
  classical
  let E : Set (Retest.FlagExponent m) :=
    (fun s : FastSlotIndex g =>
      exponentOfCoordinates m (fastSlotExponent g (fastOmega S : ℝ) 1 s.1)) '' Set.univ
  have hEfinite : E.Finite := by
    dsimp [E]
    exact (Set.finite_univ : (Set.univ : Set (FastSlotIndex g)).Finite).image _
  have hEpos : ∀ e ∈ E, 0 < e := by
    rintro e ⟨s, hs, rfl⟩
    exact fastSlot_exponent_pos g (fastOmega_pos S) (by norm_num) s
  have hEclosure : Retest.PrefixLeftFinite
      (AddSubmonoid.closure E : Set (Retest.FlagExponent m)) :=
    (Retest.PrefixLeftFinite.of_finite hEfinite).addSubmonoid_closure hEpos
  let G : Set (Retest.FlagExponent m) :=
    {e | ∃ ν ∈ fastChargeSet,
      ∃ (hν : 0 ≤ ν) (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count),
        e = exponentOfCoordinates m
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t)}
  have hG : G ⊆ AddSubmonoid.closure E := by
    intro e he
    rcases he with ⟨ν, hνset, hν, t, he⟩
    change Fin (Fintype.card (FastSlotIndex g)) at t
    change e = exponentOfCoordinates m
      (fastSlotExponent g (fastOmega S : ℝ) ν ((fastSlotEquiv g).symm t).1) at he
    change ∃ q : ℕ, (q : ℝ) = ν at hνset
    rcases hνset with ⟨q, rfl⟩
    cases hs : (fastSlotEquiv g).symm t with
    | mk slot hslot =>
      rw [hs] at he
      change e ∈ AddSubmonoid.closure E
      rw [he]
      change exponentOfCoordinates m
        (fastSlotExponent g (fastOmega S : ℝ) (q : ℝ) slot) ∈ AddSubmonoid.closure E
      cases slot with
      | charge =>
          let q' : ℕ := if q = 0 then 1 else q
          have hslotExp : fastSlotExponent g (fastOmega S : ℝ) (q : ℝ) .charge =
              q' • fastSlotExponent g (fastOmega S : ℝ) 1 .charge := by
            funext i
            by_cases hq : q = 0
            · simp [fastSlotExponent, fastChargeWeight, q', hq, Pi.smul_apply, smul_eq_mul]
            · have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
              simp [fastSlotExponent, fastChargeWeight, q', hq, hqR,
                Pi.smul_apply, smul_eq_mul]
          rw [hslotExp, fastExponentOfCoordinates_nsmul]
          apply AddSubmonoid.nsmul_mem
          apply AddSubmonoid.subset_closure
          exact ⟨⟨.charge, hslot⟩, Set.mem_univ _, rfl⟩
      | shift =>
          apply AddSubmonoid.subset_closure
          exact ⟨⟨.shift, hslot⟩, Set.mem_univ _, rfl⟩
      | shiftNode l =>
          apply AddSubmonoid.subset_closure
          exact ⟨⟨.shiftNode l, hslot⟩, Set.mem_univ _, rfl⟩
      | shiftOrdinary =>
          apply AddSubmonoid.subset_closure
          exact ⟨⟨.shiftOrdinary, hslot⟩, Set.mem_univ _, rfl⟩
      | inverse =>
          apply AddSubmonoid.subset_closure
          exact ⟨⟨.inverse, hslot⟩, Set.mem_univ _, rfl⟩
      | thetaNode c l =>
          apply AddSubmonoid.subset_closure
          exact ⟨⟨.thetaNode c l, hslot⟩, Set.mem_univ _, rfl⟩
      | thetaOrdinary c =>
          apply AddSubmonoid.subset_closure
          exact ⟨⟨.thetaOrdinary c, hslot⟩, Set.mem_univ _, rfl⟩
      | leadInverse c =>
          apply AddSubmonoid.subset_closure
          exact ⟨⟨.leadInverse c, hslot⟩, Set.mem_univ _, rfl⟩
  have hclosure : AddSubmonoid.closure G ≤ AddSubmonoid.closure E :=
    AddSubmonoid.closure_le.mpr hG
  change Retest.PrefixLeftFinite (AddSubmonoid.closure G : Set (Retest.FlagExponent m))
  apply hEclosure.mono
  intro e he
  exact hclosure he

end Hilbert16.MixedLayers
