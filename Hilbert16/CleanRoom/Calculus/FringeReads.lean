import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.Calculus.MemberReads
import Hilbert16.CleanRoom.Calculus.NodePays
import Hilbert16.CleanRoom.Calculus.NodeSizes
/-! # The bounds of two adjacent sheets over a fringe

Over a far point of a fringe the served old trials run through the inner sheet and through all points of the segment to the outer
one. The scales and the backgrounds at the inner sheet are those of its trial, so the rate has derivatives below a small power of the own
exponential. On the segment the old raw functions of the next band are bounded in its sizes, which are small against the own scale of
the band, and their defects lie below any power of its inverse exponential.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,223–241,839–869,889–1004`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)
open scoped Topology

/-! ### The scales of a band -/

/-- Far out and below the side the scales of a band are below a small power of its own exponential.
Source: `02-flags.tex:389–404`; `03-separation.tex:114–147`; `04-calculus.tex:95–127`. -/
theorem exists_scales_small {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) {δ : ℝ} (δ0 : 0 < δ) (far : ℝ) :
    ∃ L, ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).belowSide → Far (A.test i).path L z.re →
      far ≤ (((A.test i).geometry.determination sign j).scale j z).re ∧
      ∀ l, j ≤ l → ‖Complex.exp (((A.test i).geometry.determination sign j).logarithm l z)‖ ≤
        Real.exp (δ * (((A.test i).geometry.determination sign j).scale j z).re) := by
  obtain ⟨L₁, small⟩ := exists_log_small A (δ := δ / 2) (by positivity)
  obtain ⟨L₂, one⟩ := exists_log_small A one_pos
  obtain ⟨L₃, error⟩ := exists_error A one_pos
  refine ⟨max (max L₁ L₂) (max L₃ (max far 0)), fun i sign j z hz ready => ?_⟩
  obtain ⟨x1, hx⟩ := small i sign j z hz (ready.mono ((le_max_left _ _).trans (le_max_left _ _)))
  have own := (one i sign j z hz (ready.mono ((le_max_right _ _).trans (le_max_left _ _)))).2
  have err := error i sign j z hz.1 (ready.mono ((le_max_left _ _).trans (le_max_right _ _)))
  have level := ready.mono ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨?_, fun l hl => ?_⟩
  · have := (le_max_left far 0).trans (level.log j)
    linarith
  · rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have real := (abs_le.mp ((A.test i).geometry.angular_real sign j l z hl hz.1)).2
    have order : (A.test i).path.referenceLog l z.re ≤ (A.test i).path.referenceLog j z.re := by
      rcases hl.eq_or_lt with rfl | lt
      · exact le_rfl
      · have := (le_max_right far 0).trans (level.gap j l lt)
        linarith
    linarith

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}

section Definitions

variable (symbols : OwningDerivativeSymbols S.context) (A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool)

/-- The equations at a determination of the next band are within one half of an isomorphism also in the reading with all representatives. -/
theorem close_reading {sign : Bool} {j : Fin m} {L : Tag} {x : ComplexSpace ((n + q) + k)}
    (e : ∀ r, RepresentativeAt ((P.equation r).raw sign ⟨j.castSucc, 0⟩) L x) (close : EquationsClose P J sign j L x) :
    ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun x r => Reading.value (At := sourceAtlas symbols A₀) (sign := sign) (p := j.castSucc) (.equation r) 0 (.full L) x) x).comp
        (unknownInclusion n k q))‖ ≤ 1 / 2 := by
  have near : (fun x r => Reading.value (At := sourceAtlas symbols A₀) (sign := sign) (p := j.castSucc) (.equation r) 0 (.full L) x)
      =ᶠ[𝓝 x] fun x r => ((P.equation r).raw sign ⟨j.castSucc, 0⟩).value (e r).representative x := by
    have each (r : Fin q) := Reading.value_packet (symbols := symbols) (A := A₀) (s := .equation r)
      (α := (0 : Space j.castSucc.val)) (e r)
    filter_upwards [eventually_all.mpr each] with y hy
    exact funext hy
  rw [near.fderiv_eq]
  exact close e

/-- In a band the bounds of a source are those of its packet. -/
theorem source_bound {sign : Bool} {j : Fin m} {s : Source m q} {α : Space j.castSucc.val} {L : Tag} {x : ComplexSpace ((n + q) + k)} {d : ℕ}
    {size mass : ℝ} : LiftedBound ((sourceAtlas symbols A₀ s).raw sign ⟨j.castSucc, α⟩) L x d size mass ↔
      LiftedBound ((packetAtlas symbols A₀ s).raw sign ⟨j.castSucc, α⟩) L x d size mass := by
  rw [sourceAtlas_band]

/-- The segment of a node runs from the outer to the inner sheet. -/
theorem GraphNode.between_segment {sign : Bool} {j : Fin m} (g : GraphNode G sign j) (t : ℝ) : (g.toNode symbols A₀).between t g.point =
    segmentAt ((G.atDepth sign j.succ).graphInput g.outer.representative g.point)
      ((G.atDepth sign j.castSucc).graphInput g.inner.representative g.point) t := by
  have one : (G.atDepth sign j.succ).graphInput g.outer.representative g.point + (1 : ℝ) • direction (unknownCoordinate n k)
      (fun r z => (z : NodePoint symbols A₀ sign j).step r) (g.toNode symbols A₀) g.point =
        (G.atDepth sign j.castSucc).graphInput g.inner.representative g.point := congrFun (g.toNode_inner symbols A₀) g.point
  unfold segmentAt
  rw [← one, one_smul, add_sub_cancel_left]
  rfl

end Definitions

namespace SheetService

end SheetService

end Hilbert16.CleanRoom.Series
