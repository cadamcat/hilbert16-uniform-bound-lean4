import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedLabelSets
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TerminalReads
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.Retest.FormalArray
/-! # The terminal labels of a solved member over its room

A terminal label of the solved core is the old raw pulled along the terminal sheet, cut to the inputs whose ordinary part lies in the
coefficient domain of the label. So it is defined at a point where the pulled raw is represented at the last determination and the
ordinary value of the test lies in that domain. The terminal labels which a request reads are new labels of the request over the empty
request, so a room which fits the request puts the ordinary values of its tests in their coefficient domains.
Source: `03-separation.tex:91–98`; `04-calculus.tex:46–57,90–109,1068–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

theorem leaf_injective {ν ν' : Space m} (h : PacketLabel.leaf m ν = PacketLabel.leaf m ν') : ν = ν' :=
  eq_of_heq (Sigma.mk.inj_iff.mp h).2

/-- The ordinary part of the input of a test is its ordinary value. -/
theorem input_ordinaryPart {W : PacketRequest m n k b} (T : PacketTest F n b W) (z : ℂ) :
    (fun j => T.input z (Fin.castAdd k j)) = T.ordinary.value z := by
  funext j
  simp only [PacketTest.input, Fin.append_left]

section Core

variable (D : PullRoom G) {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)
  (hC : clean = true → C.tree.array.IsPositive)
  (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
  (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y))
  (tag : G.Lift) (direction : Fin (n + k)) (lists : ItemDomainLists m n b)

local notation "solved" => listedCore (seriesCore G D path C clean hC inside marks) tag direction lists

/-- The terminal labels are covered where the pulled old raws are represented at the last determination and the ordinary values lie
in the coefficient domains. Source: `04-calculus.tex:90–109,1068–1105`. -/
theorem terminalCovered_of_pulled {W : PacketRequest m n k b} (T : PacketTest F n b W) (last : Bool → G.Lift)
    (Y Y' : Finset (Bool × PacketLabel m)) (H : RateThreshold m)
    (pulled : ∀ sign (ν : Space m), (sign, PacketLabel.leaf m ν) ∈ Y → ∀ sign' j' z, z ∈ (T.geometry.room sign' j').belowSide →
      H.Ready T.path z.re → Nonempty (RepresentativeAt ((G.atDepth sign (PacketLabel.leaf m ν).1).pullback G.erase
        ((scalarLabels G C.toPacketAtlas clean hC).raw sign (PacketLabel.leaf m ν))) (last sign) (T.input z)))
    (inRoom : ∀ sign (ν : Space m), (sign, PacketLabel.leaf m ν) ∈ Y → ∀ sign' j' z, z ∈ (T.geometry.room sign' j').belowSide →
      H.Ready T.path z.re → T.ordinary.value z ∈ ((scalarLabels G C.toPacketAtlas clean hC).coefficient sign ν).domain)
    (background : ∀ l sign (ν : Space m), (sign, PacketLabel.leaf m ν) ∈ Y' →
      NewBackgroundLabel solved (PacketRequest.empty W.ordinary) W l sign (PacketLabel.leaf m ν) → ∀ sign' j' z,
      z ∈ (T.geometry.room sign' j').belowSide → H.Ready T.path z.re →
        Nonempty (RepresentativeAt (((solved).backgroundAtlas l).raw sign (PacketLabel.leaf m ν)) (last sign) (T.input z))) :
    TerminalCovered D path C clean hC inside marks tag direction lists T last Y Y' H where
  main sign ν hy sign' j' z hz ready := by
    obtain ⟨r⟩ := pulled sign ν hy sign' j' z hz ready
    have mem : T.input z ∈ leafRoom (k := k)
        (fun sign ν => ((scalarLabels G C.toPacketAtlas clean hC).coefficient sign ν).domain) sign (PacketLabel.leaf m ν) := by
      intro ν' e
      rw [← leaf_injective e, input_ordinaryPart]
      exact inRoom sign ν hy sign' j' z hz ready
    exact ⟨cutRepresentative r (leafRoom_open (fun sign ν => ((scalarLabels G C.toPacketAtlas clean hC).coefficient sign ν).domain_open)
      sign _) mem⟩
  background := background

set_option maxHeartbeats 600000 in
/-- At the terminal depth the old leaves and the limiting Jacobian pay the pulled labels. The fitted coefficient
rooms then pay the cuts of the requested main and background occurrences. Source: `04-calculus.tex:90–109,889–906,1068–1105`. -/
theorem terminalCovered_of_leaf_rooms {W : PacketRequest m n k b} (T : PacketTest F n b W) (last : Bool → G.Lift)
    (Y Y' : Finset (Bool × PacketLabel m)) (H : RateThreshold m) (rules : GraphRules G)
    {c η : ℝ} (c0 : 0 < c) (η0 : 0 ≤ η) (regular : RegularBelow S (limitJacobian P) c η)
    {Z : Set (ComplexSpace (n + q))} {t : Finset (OldItem m q)}
    (over : LeavesOver (contextSymbols S) C.toPacketAtlas clean (rawLabels t) Z)
    (over' : ∀ l, LeavesOver (contextSymbols S) (C.backgroundAtlas l) true (rawLabels t) Z)
    (margin : ∀ sign (x : ComplexSpace ((n + q) + k)), ordinaryPart (n + q) k x ∈ Z →
      ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
        ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value (ordinaryPart (n + q) k y)) x).comp
          (unknownInclusion n k q))‖ ≤ 1 / 2)
    (image : ∀ x ∈ closure W.ordinary.larger, x ∈ G.ordinary.complexDomain ∧ G.ordinary.complexInput x ∈ Z)
    (cover : ∀ y ∈ Y, coverItems (contextSymbols S) C.toPacketAtlas clean hC y.1 y.2 ⊆ t)
    (cover' : ∀ l, ∀ y ∈ Y', coverItems (contextSymbols S) (C.backgroundAtlas l) true (fun _ => C.background_positive l) y.1 y.2 ⊆ t)
    (fit : ∀ sign ν, (sign, PacketLabel.leaf m ν) ∈ Y →
      closure W.ordinary.larger ⊆ ((scalarLabels G C.toPacketAtlas clean hC).coefficient sign ν).domain)
    (fit' : BackgroundRoomFits solved (PacketRequest.empty W.ordinary) W) :
    TerminalCovered D path C clean hC inside marks tag direction lists T last Y Y' H := by
  have ordinary {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).belowSide) :
      T.ordinary.value z ∈ closure W.ordinary.larger :=
    subset_closure (T.room_ordinary_range (BandRoom.belowSide_subset_domain _ hz)).2
  have sheet (sign : Bool) {sign' : Bool} {j' : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign' j').belowSide) :
      Nonempty (VectorRepresentativeAt (G.atDepth sign (Fin.last m)) (last sign) (T.input z)) := by
    refine rules.terminal sign (last sign) (T.input z) ?_
    change (fun j => T.input z (Fin.castAdd k j)) ∈ G.ordinary.complexDomain
    rw [input_ordinaryPart]
    exact (image _ (ordinary hz)).1
  have imageAt {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).belowSide) :
      G.ordinary.complexInput (ordinaryPart n k (T.input z)) ∈ Z := by
    change G.ordinary.complexInput (fun j => T.input z (Fin.castAdd k j)) ∈ Z
    rw [input_ordinaryPart]
    exact (image _ (ordinary hz)).2
  refine terminalCovered_of_pulled D path C clean hC inside marks tag direction lists T last Y Y' H ?_ ?_ ?_
  · intro sign ν hy sign' j' z hz _
    obtain ⟨s⟩ := sheet sign hz
    exact terminal_label_covered (G := G) (clean := clean) (sign := sign) (ν := ν) (t := t) (Z := Z)
      (L := last sign) (y := T.input z) (contextSymbols S) C.toPacketAtlas hC c0 η0 regular over margin
      (cover (sign, PacketLabel.leaf m ν) hy) s (imageAt hz)
  · exact fun sign ν hy _ _ _ hz _ => fit sign ν hy (ordinary hz)
  · intro l sign ν hy needed sign' j' z hz _
    obtain ⟨s⟩ := sheet sign hz
    have oldLabels := cover' l (sign, PacketLabel.leaf m ν) hy
    obtain ⟨r⟩ := terminal_label_covered (G := G) (clean := true) (sign := sign) (ν := ν) (t := t) (Z := Z)
      (L := last sign) (y := T.input z) (contextSymbols S) (C.backgroundAtlas l) (fun _ => C.background_positive l)
      c0 η0 regular (over' l) margin oldLabels s (imageAt hz)
    let Φ := backgroundLabels G C l
    have mem : T.input z ∈ leafRoom (k := k) (fun sign ν => (Φ.coefficient sign ν).domain) sign (PacketLabel.leaf m ν) := by
      intro ν' e
      rw [← leaf_injective e, input_ordinaryPart]
      exact fit' l sign (PacketLabel.leaf m ν) rfl needed (ordinary hz)
    exact ⟨cutRepresentative r (leafRoom_open (fun sign ν => (Φ.coefficient sign ν).domain_open) sign _) mem⟩

/-- A terminal label which a request reads is a new label of the request over the empty request.
Source: `03-separation.tex:91–98,1146–1162`; `04-calculus.tex:46–57,141–158`. -/
theorem newLabel_of_mainLabelsOf {W : PacketRequest m n k b} {sign : Bool} {ν : Space m}
    (h : (sign, PacketLabel.leaf m ν) ∈ mainLabelsOf D path C clean hC inside marks tag direction lists W) (O : OrdinaryRoom n b) :
    PacketRequest.NewLabel (solved) (PacketRequest.empty O) W sign (PacketLabel.leaf m ν) := by
  classical
  simp only [mainLabelsOf, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_flatMap, List.mem_cons,
    Finset.mem_toList] at h
  rcases h with (hl | ⟨v, hv, e⟩) | ⟨t, ht, e | ⟨a, ha, e⟩⟩
  · exact Or.inl ⟨hl, Finset.notMem_empty _⟩
  · unfold memberUseLabel at e
    split_ifs at e
    · exact Or.inr (Or.inl ⟨v, hv, List.not_mem_nil, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩)
    · exact absurd (congrArg Sigma.fst (Prod.mk.inj e).2) (Fin.castSucc_lt_last v.owner).ne
  · exact absurd (congrArg Sigma.fst (Prod.mk.inj e).2) (Fin.castSucc_lt_last t.band).ne'
  · obtain ⟨hs, hα⟩ := Prod.mk.inj e
    have mem := ((sourcePrefixTruncation (solved).tree t.sign t.band t.prefixValues t.budget).exact_terms a).mp ha
    subst hs
    exact Or.inr (Or.inr ⟨t, ht, List.not_mem_nil, a, mem.2, Or.inl ⟨rfl, mem.1, hα.symm⟩⟩)

end Core

#print axioms terminalCovered_of_pulled
#print axioms terminalCovered_of_leaf_rooms
#print axioms newLabel_of_mainLabelsOf

end Hilbert16.CleanRoom.Series
