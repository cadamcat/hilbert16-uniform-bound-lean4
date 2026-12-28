import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.NormalizationGrowth
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.ServedBandReads
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.SolvedLabelGrowth
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Retest.PrefixSupport
/-! # The reads of a member and of its backgrounds

The old backgrounds of a packet with differentiated bounds are bounded with their derivatives by one constant below the sides. At the
root the raw function of a scalar is the central one, and the backgrounds of the new test are evaluated below the real ray as well. So
the sheets over all bands are read for a scalar and for its backgrounds, in the sizes of the bands, and for the backgrounds themselves
at one constant.
Source: `03-separation.tex:91–205,276–277`; `04-calculus.tex:46–77,90–158,233–241,905–977`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)
open scoped Topology

section Flat

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The zero prefixes of an atlas, at all points of a family below the sides and off the earlier collars: derivatives below one constant,
defects below a multiple of those of the band. Source: `04-calculus.tex:59–72,95–127,154,198–202`. -/
def FlatPaid (A : ControlledPacketTests F b R ι) (mark : ι → Bool → Fin m → Tag) (V : PacketAtlas Tag F n b) (d : ℕ) (H : RateThreshold m)
    (M K p : ℝ) : Prop :=
  ∀ i sign (j : Fin m), ∀ z ∈ (A.test i).admittedRegion H sign j .band, OffCollars (A.test i).geometry sign j z →
    LiftedBound (V.raw sign ⟨j.castSucc, 0⟩) (mark i sign j) ((A.test i).input z) d M
      (K * defectSize ((A.test i).geometry.determination sign j) j p z)

/-- The backgrounds of a packet with differentiated bounds. Source: `04-calculus.tex:59–72,95–127,154,198–202`. -/
theorem flat_of_bounds {A : ControlledPacketTests F b R ι} {C : PacketCore Tag F n b} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E) {d : ℕ} (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ R.derivatives) :
    ∃ M, ∀ l, FlatPaid A (fun i => (E i).lift) (C.backgroundAtlas l) d B.threshold M (B.sourceCount * B.constant)
      (B.sourcePrecision * B.sourcePrecision) := by
  obtain ⟨M, jets⟩ := B.background_jets
  refine ⟨M, fun l i sign j z hz clear => ?_⟩
  have room := BandRoom.belowSide_subset_domain _ hz.1
  have defects := (object_defects B R.refines_refl words (a := .background sign j l) (Or.inr (Or.inl ⟨l, rfl⟩)) room hz.2.2 ⟨hz, trivial⟩ clear).2
  have h : LiftedBound _ _ _ _ _ _ := LiftedBound.of_evaluation ((E i).background sign j l) room
    (fun w hw => jets i sign j l w (words w hw) z hz.1 hz.2.2) defects
  rw [(E i).background_lift, C.background_raw_identity] at h
  exact h

end Flat

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}

/-- The backgrounds of the old answers are bounded at the trials through the sheets. Source: `04-calculus.tex:59–72,95–127`. -/
theorem SheetService.placed_of_flat (X : SheetService G V mark branch J ρ O A N) {symbols : OwningDerivativeSymbols S.context}
    {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool} {d : ℕ} {H : RateThreshold m} {M K p : ℝ}
    (paid : FlatPaid X.serving.actual X.old A₀ d H M K p) (common : CommonFar X.serving.actual H) :
    X.Placed symbols A₀ clean {.raw .main 0} d H (fun _ _ _ _ => M) K p := by
  intro a z at' ready same a' ν ha here hν
  obtain ⟨rfl, rfl⟩ : a' = .main ∧ ν = 0 := by
    have := Finset.mem_singleton.mp ha
    injection this with h1 h2
    exact ⟨h1, h2⟩
  have h := paid a (X.trials.sign a) (X.trials.band a) z (Place.admitted X at' common ready) (Place.off X at')
  rw [defectSize_congr same] at h
  rw [prefixOf_zero, sourceAtlas_band]
  exact h

/-! ### The root below the real ray -/

/-- The central function at the root is read for both signs together. Source: `04-calculus.tex:90–109,233–241`. -/
theorem rootAtlas_read (rules : ∀ (sign sign' : Bool) (j : Fin m) (first : j.val = 0) (L : G.Lift) (y : ComplexSpace (n + k))
    (s : VectorRepresentativeAt (G.atDepth sign j.castSucc) L y) (s' : VectorRepresentativeAt (G.atDepth sign' j.castSucc) L y),
      (G.atDepth sign j.castSucc).graphInput s.representative y = (G.atDepth sign' j.castSucc).graphInput s'.representative y)
    (A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)) (positive : 0 < m) {K : PacketCore G.Lift F n b} {T : PacketTest F n b c}
    (seed : PacketFlagEvaluation K T) : RootRead (rootAtlas A₀ positive) T seed.lift := by
  intro sign j first z hz s sign' s' h
  have root : (⟨j.castSucc, 0⟩ : PacketLabel m).1 = 0 := Fin.ext first
  have e : ∀ sign, (rootAtlas A₀ positive).raw sign ⟨j.castSucc, 0⟩ = A₀.central := fun sign => rootRaw_root A₀ sign root
  have lift := first_lift seed sign' sign first
  revert s' h
  rw [lift, e, e]
  intro s' h
  rw [rules sign sign' j first _ _ s s']
  exact h

/-- The backgrounds are read below the real ray through the evaluation of the new ones. Source: `04-calculus.tex:141–158,233–241`. -/
theorem background_read {K : PacketCore G.Lift F n b} {C : PacketCore Tag F (n + q) (Fin.append b u)}
    (backgrounds : ∀ sign j l, K.background sign j l = (G.atDepth sign j.castSucc).pullback G.erase (C.background sign j l))
    {T : PacketTest F n b c} (seed : PacketFlagEvaluation K T) (l : Fin m) : RootRead (C.backgroundAtlas l) T seed.lift := by
  intro sign j first z hz s _ _ _
  obtain ⟨r⟩ := exists_representative (seed.background sign j l) hz
  rw [seed.background_lift] at r
  revert r
  rw [backgrounds, C.background_raw_identity]
  intro r
  have same := graphInput_germ (r.same_lift.trans s.same_lift.symm) r.contains.1 s.contains
  refine ⟨⟨r.representative.scalar, ?_, r.representative.same_lift.trans (congrArg G.erase r.same_lift)⟩⟩
  rw [← same.eq_of_nhds]
  exact r.contains.2

#print axioms flat_of_bounds
#print axioms SheetService.placed_of_flat
#print axioms rootAtlas_read
#print axioms background_read

end Hilbert16.CleanRoom.Series
