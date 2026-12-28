import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.Pending.SectionBackgroundJets
import Hilbert16.OrdinaryProducers.Pending.SectionBackgroundRawGrowth
import Hilbert16.OrdinaryProducers.Pending.SectionBackgroundRawSide
import Hilbert16.OrdinaryProducers.Pending.SectionRawGrowth
import Hilbert16.OrdinaryProducers.Pending.SectionSafeColumn
import Hilbert16.OrdinaryProducers.Pending.SectionSideGrowth
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.OrdinaryProducers.SectionFamily
import Hilbert16.OrdinaryProducers.SectionGrowthJets
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionResponse
import Hilbert16.OrdinaryProducers.SectionRoom
/-!
# Uniform growth along the ordinary zero section

Projected jets retain the original bounds on the band proper, the owning
fringe, background comparisons, and safe columns. The common constant and
numerical thresholds are unchanged.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Hilbert16.Blueprint

variable {n k : ℕ}

variable {Tag : Type} {m : ℕ} {F : FlagSignature m k} {ι : Type}
  {C : PacketCore Tag F (n + 1) 0}
  {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
  (A : ControlledPacketTests F (0 : Space (n + 1)) W ι)
  (E : ∀ i, PacketEvaluation C (A.test i))
  (B : UniformPacketBounds A E)
  (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
    complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))

theorem projectUniform_background_join
    (i : ι) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) (l : Fin m) (z : ℂ)
    (hz : z ∈ ((projectPacketTest (A.test i) (hsec i)).geometry.room sign j).collar)
    (hready : B.threshold.Ready (projectPacketTest (A.test i) (hsec i)).path z.re) :
    ‖((projectPacketEvaluation (A.test i) (hsec i) (E i)).background sign j l).jet [] z -
        ((projectPacketEvaluation (A.test i) (hsec i) (E i)).background sign
          ⟨j.val + 1, hj⟩ l).jet [] z‖ ≤
      B.constant * Real.exp (-B.joinPrecision *
        (projectPacketTest (A.test i) (hsec i)).path.joinCost j z.re) := by
  have hgeom : (projectPacketTest (A.test i) (hsec i)).geometry = (A.test i).geometry := rfl
  have hpath : (projectPacketTest (A.test i) (hsec i)).path = (A.test i).path := rfl
  have hz' : z ∈ ((A.test i).geometry.room sign j).collar := by
    simpa [hgeom] using hz
  have hready' : B.threshold.Ready (A.test i).path z.re := by
    simpa [hpath] using hready
  have hold := B.background_join i sign j hj l z hz' hready'
  have hjet₁ := projectPacketEvaluation_background_jet (hsec i) (E i) sign j l [] z
  have hjet₂ := projectPacketEvaluation_background_jet (hsec i) (E i) sign ⟨j.val + 1, hj⟩ l [] z
  have hempty : embedZeroSectionWord n k ([] : List (ComplexDerivativeSlot (n + k))) = [] := rfl
  rw [hjet₁, hjet₂, hempty, hpath]
  exact hold

theorem projectUniform_background_fringe
    (i : ι) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) (l : Fin m) (z : ℂ)
    (hz : z ∈ ((projectPacketTest (A.test i) (hsec i)).geometry.room sign j).fringe)
    (hready : B.threshold.Ready (projectPacketTest (A.test i) (hsec i)).path z.re) :
    ‖((projectPacketEvaluation (A.test i) (hsec i) (E i)).background sign j l).jet [] z -
        ((projectPacketEvaluation (A.test i) (hsec i) (E i)).background sign
          ⟨j.val + 1, hj⟩ l).jet [] z‖ ≤
      B.constant * Real.exp (-B.fringePrecision *
        (((projectPacketTest (A.test i) (hsec i)).geometry.determination sign j).scale j z).re) := by
  have hgeom : (projectPacketTest (A.test i) (hsec i)).geometry = (A.test i).geometry := rfl
  have hpath : (projectPacketTest (A.test i) (hsec i)).path = (A.test i).path := rfl
  have hz' : z ∈ ((A.test i).geometry.room sign j).fringe := by
    simpa [hgeom] using hz
  have hready' : B.threshold.Ready (A.test i).path z.re := by
    simpa [hpath] using hready
  have hold := B.background_fringe i sign j hj l z hz' hready'
  have hjet₁ := projectPacketEvaluation_background_jet (hsec i) (E i) sign j l [] z
  have hjet₂ := projectPacketEvaluation_background_jet (hsec i) (E i) sign ⟨j.val + 1, hj⟩ l [] z
  have hempty : embedZeroSectionWord n k ([] : List (ComplexDerivativeSlot (n + k))) = [] := rfl
  simp only [hjet₁, hjet₂, hempty, hgeom]
  exact hold

/-- Above a ready interval of the projected path, some height carries a projected
safe column. The interval length is the old one. -/
theorem projectUniform_safe_columns (i : ι) (a : ℝ)
    (hstart : (projectPacketTest (A.test i) (hsec i)).geometry.commonStart < a)
    (hready : ∀ u ∈ Set.Icc a (a + (pullbackPacketRequest W).safeIntervalLength),
      B.threshold.Ready (projectPacketTest (A.test i) (hsec i)).path u) :
    ∃ u ∈ Set.Icc a (a + (pullbackPacketRequest W).safeIntervalLength),
      SafeColumn (projectPacketEvaluation (A.test i) (hsec i) (E i))
        B.threshold B.constant u := by
  have hpath : (projectPacketTest (A.test i) (hsec i)).path = (A.test i).path := rfl
  have hlen : (pullbackPacketRequest W).safeIntervalLength = W.safeIntervalLength := rfl
  have hstart' : (A.test i).geometry.commonStart < a := hstart
  have hready' : ∀ u ∈ Set.Icc a (a + W.safeIntervalLength),
      B.threshold.Ready (A.test i).path u := by
    intro u hu
    have hu' : u ∈ Set.Icc a (a + (pullbackPacketRequest W).safeIntervalLength) := by
      simpa [hlen] using hu
    simpa [hpath] using hready u hu'
  obtain ⟨u, hu, hS⟩ := B.safe_columns i a hstart' hready'
  refine ⟨u, ?_, projectSafeColumn A E B hsec i u hS⟩
  simpa [hlen] using hu

#print axioms projectPacketEvaluation_raw_jet
#print axioms projectPacketEvaluation_backgroundRaw_jet
#print axioms projectPacketEvaluation_background_jet
#print axioms requestedBackground_of_pullback
#print axioms projectUniform_raw_growth
#print axioms projectUniform_side_growth
#print axioms projectUniform_background_raw_growth
#print axioms projectUniform_background_raw_side
#print axioms projectUniform_background_jets
#print axioms projectUniform_background_join
#print axioms projectUniform_background_fringe
#print axioms projectSafeColumn
#print axioms projectUniform_safe_columns

end Hilbert16.OrdinaryProducers
