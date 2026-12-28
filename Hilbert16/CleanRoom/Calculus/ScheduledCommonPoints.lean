import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.JetStrips
import Hilbert16.CleanRoom.Calculus.RealNeighbourhoods
import Hilbert16.CleanRoom.Calculus.WideBranchRays
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # One ordinary neighborhood for the real branch

The real square is read on a fixed neighborhood. The radius in
the implicit comparison comes from the order-zero estimate there.
All higher branch jets and the pulled back backgrounds are read
on this same smaller neighborhood.
Source: `04-calculus.tex:46–77,540–605,663–694,795–869,943–967`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CoreSquare

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth

variable {Tag T₀ Lift : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀} {S : CoreSquare P}

def CommonPointReads (S : CoreSquare P) : Prop :=
  ∃ N : Set (Space (n + q)), IsOpen N ∧ Fin.append b u ∈ N ∧ ∀ d, ∃ jets, S.PointReadsIn N d jets

theorem CommonPointReads.branch (fixed : S.CommonPointReads) (anchors : PacketRegimeWitness C₀)
    {level : ℝ} (nonneg : 0 ≤ level) (region : farFree F level ⊆ S.context.freeDomain)
    (room : CoreRoom S) (B : RealOrdinaryBranch room.problem) {ρ : ℝ} (radius : 0 < ρ) :
    ∃ V : Set (Space n), IsOpen V ∧ b ∈ V ∧ ∀ d, ∃ jets, S.BranchTestJetsIn room B d V jets ρ := by
  obtain ⟨N, opened, centre, points⟩ := fixed
  obtain ⟨κ, pos, all⟩ := branchRayJets_at S anchors room B opened centre radius
  obtain ⟨box, V, compact, fit, openV, inV, strips⟩ :=
    exists_jetStrips b (isOpen_ball (x := Blueprint.complexify b) (ε := κ)) (mem_ball_self pos)
  refine ⟨V, openV, inV, fun d => ?_⟩
  obtain ⟨jets, read⟩ := points d
  exact branchTestJets_at anchors nonneg region room B d (all d jets read) compact fit strips

theorem CommonPointReads.backgrounds (fixed : S.CommonPointReads)
    {near₂ : Set (ComplexSpace (n + q))} (room₂ : RealNeighbourhood S.context near₂)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom S) (B : RealOrdinaryBranch room.problem)
    (Z : PacketCore Lift F n b) (source : Z.realDomain ⊆ room.problem.sourceDomain)
    (freeInside : Z.freeDomain ⊆ S.context.freeDomain)
    (backgrounds : ∀ x ∈ Z.realDomain, Z.realBackgroundFunction x =
      S.context.realBackgroundFunction (realOrdinaryGraphInput x (B.value x)))
    (old : ∀ J, WindowBackgroundsIn S.context near₂ J) :
    ∃ near : Set (ComplexSpace n), RealNeighbourhood Z near ∧ ∀ J, WindowBackgroundsIn Z near J := by
  obtain ⟨N, opened, centre, points⟩ := fixed
  obtain ⟨box₂, N₂, compact₂, fit₂, openN, inN, strips⟩ :=
    exists_jetStrips (Fin.append b u) room₂.opened room₂.contains
  obtain ⟨ρ, radius, ρFit⟩ := Metric.isOpen_iff.mp openN _ inN
  obtain ⟨κ, pos, all⟩ := branchRayJets_at S anchors room B opened centre radius
  have ordinary := realPart_neighbourhood Z.ordinaryDomain_open Z.ordinary_contains
  let near := ball (Blueprint.complexify b) κ ∩
    (ball (Blueprint.complexify b) ρ ∩ {z : ComplexSpace n | (fun j => (z j).re) ∈ Z.ordinaryDomain})
  have nearRoom : RealNeighbourhood Z near := ⟨isOpen_ball.inter (isOpen_ball.inter ordinary.1),
    ⟨mem_ball_self pos, mem_ball_self radius, ordinary.2.1⟩, fun x hx => ordinary.2.2 x hx.2.2⟩
  refine ⟨near, nearRoom, fun J => ?_⟩
  obtain ⟨jets, read⟩ := points J
  exact windowBackground_at S room B Z source freeInside backgrounds J (old J)
    compact₂ fit₂ strips radius ρFit (all J jets read) nearRoom inter_subset_left fun _ hx => hx.2.1

#print axioms CommonPointReads.branch
#print axioms CommonPointReads.backgrounds

end Hilbert16.CleanRoom.CoreSquare
