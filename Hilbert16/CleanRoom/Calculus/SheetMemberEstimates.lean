import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
/-! # The estimates of a solved member from one sheet service

One sheet service of the graph over a family serves the trials of the old answer. What the old answer pays on these trials for the
member and for its backgrounds reads the sheets on the bands and serves them over the fringes, at the marks of the free paths. Where
the solved functions have the same germs at the lifts of an evaluation and at these marks, the evaluated solved member has its
estimates at points and its transitions.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–158,280–306,494–537,889–1105`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)
open scoped Topology
open SheetService (memberAtlas memberClean)

section Thresholds

variable {m k : ℕ} {F : FlagSignature m k}

/-- A path far out at one level is ready for the threshold of this level. -/
theorem ready_of_far {P : FreePath F} {L u : ℝ} (h : Far P L u) : (farThreshold m L).Ready P u := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      exact h.log j
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      exact h.rate j
  · obtain ⟨i, _, he⟩ := List.mem_flatMap.mp he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have ij : i < j := by simpa using hj
    change L ≤ P.referenceLog i u + -1 * P.referenceLog j u
    linarith [h.gap i j ij]

/-- The threshold of a level is ready where the threshold of a higher level is. -/
theorem farThreshold_mono {P : FreePath F} {L L' u : ℝ} (h : (farThreshold m L').Ready P u) (le : L ≤ L') :
    (farThreshold m L).Ready P u :=
  ready_of_far ((farThreshold_ready h).mono le)

end Thresholds

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

section Payments

variable {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}
  {symbols : OwningDerivativeSymbols S.context} {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool}

end Payments

/-- A flag evaluation on a test at other items is one on the test. -/
def flagOfItems {T' : Type} {K : PacketCore T' F n b} {Q : PacketRequest m n k b} {T : PacketTest F n b Q} {S' : PacketRequest m n k b}
    (E : PacketFlagEvaluation K (T.withItems S')) : PacketFlagEvaluation K T :=
  { E with }

section Core

variable (D : PullRoom G) {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)
  (hC : clean = true → C.tree.array.IsPositive)
  (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
  (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y))
  (tag : G.Lift) (direction : Fin (n + k)) (lists : ItemDomainLists m n b)

local notation "solved" => listedCore (seriesCore G D path C clean hC inside marks) tag direction lists

/-- The logarithms of a solved member are the old ones pulled to the sheets. -/
theorem solved_logarithm (logs : C.logarithm = S.context.logarithm) (sign : Bool) (j l : Fin m) :
    (solved).logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l) := by
  rw [← logs]
  rfl

/-- The kept items and finite demands depend only on the symbolic
member, its logarithms and the gain. They are shared by both types of
sheet service. -/
def sheetMemberDemandPlan (logs : C.logarithm = S.context.logarithm) {gain c₀ : ℝ}
    (gain0 : 0 < gain) (c0 : 0 < c₀)
    (low : ∀ sign (j : Fin m), ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g) :=
  exists_member_estimates_lists D path C clean hC inside marks tag direction
    (fun sign j => congrFun (congrFun (congrFun logs sign) j) j) gain0 c0 low

end Core

end Hilbert16.CleanRoom.Series
