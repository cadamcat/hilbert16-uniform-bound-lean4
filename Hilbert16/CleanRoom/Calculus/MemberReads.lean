import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.ServedBandReads
import Hilbert16.CleanRoom.Calculus.SolvedLabelGrowth
/-! # The reads of a member and of its backgrounds

The old backgrounds of a packet with differentiated bounds are bounded with their derivatives by one constant below the sides. At the
root the raw function of a scalar is the central one, and the backgrounds of the new test are evaluated below the real ray as well. So
the sheets over all bands are read for a scalar and for its backgrounds, in the sizes of the bands, and for the backgrounds themselves
at one constant.
Source: `03-separation.tex:91–205,276–277`; `04-calculus.tex:46–77,90–158,233–241,905–977`. -/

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

/-! ### The root below the real ray -/

end Hilbert16.CleanRoom.Series
