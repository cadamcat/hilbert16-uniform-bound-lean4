import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformDatumLaw
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Retest.FormalArray
/-! # The polynomial realization alone does not ensure the packet law

Removing the terminal representatives preserves the ordinary
polynomial, its signed coefficients, the real domain and the
reference regime. The request to read a terminal label on the
first band still needs those representatives.
Source: `03-separation.tex:91–112`, `04-calculus.tex:95–109,245–313`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Tools.TrimmedTest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom Hilbert16.LocalElimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b} (K : PacketCore T F n b)

def missing (T : Type) (l : ℕ) : LiftedFunction T l where
  Representative := Empty
  tag := fun r => nomatch r
  domain := fun r => nomatch r
  domain_open := fun r => nomatch r
  value := fun r => nomatch r
  smooth := fun r => nomatch r
  overlap := fun r => nomatch r

def nonterminal (sign : Bool) (α : PacketLabel m) : LiftedFunction T (n+k) :=
  if α.1.val = m then missing T (n+k) else K.raw sign α

theorem root_unchanged (sign : Bool) :
    nonterminal K sign (PacketLabel.root m) = K.raw sign (PacketLabel.root m) := by
  have pos := K.firstBand.isLt
  exact ite_eq_right (show (0 : ℕ) ≠ m by omega)

def trimmedAtlas : PacketAtlas T F n b :=
  { K.toPacketAtlas with
    raw := nonterminal K
    raw_independent := by
      intro sign α
      unfold nonterminal
      split
      · exact fun r => Empty.elim r
      · exact K.raw_independent sign α
    root_coverage := by
      intro sign
      rw [root_unchanged]
      exact K.root_coverage sign
    root_identity := by
      intro sign
      rw [root_unchanged]
      exact K.root_identity sign
    terminal_identity := by
      intro sign ν
      rw [nonterminal,ite_eq_left (show (PacketLabel.leaf m ν).1.val = m from rfl)]
      exact fun r => Empty.elim r
    absent_raw := by
      intro sign j α a ha
      by_cases last : (PacketLabel.child j α a).1.val = m
      · rw [nonterminal,ite_eq_left last]
        exact fun r => Empty.elim r
      · rw [nonterminal,ite_eq_right last]
        exact K.absent_raw sign j α a ha }

def trimmed : PacketCore T F n b :=
  { K with
    toPacketAtlas := trimmedAtlas K
    realRawRoot := by
      intro sign x hx
      change Nonempty (RepresentativeAt (nonterminal K sign (PacketLabel.root m)) _ _)
      rw [root_unchanged]
      exact K.realRawRoot sign x hx }

theorem needs_terminal (data : PacketData K) :
    Nonempty (K.raw true (PacketLabel.leaf m 0)).Representative := by
  let use : PacketDomainUse m := ⟨true,PacketLabel.leaf m 0,none,K.firstBand,.band⟩
  let R : PacketRequest m n k b := { (PacketRequest.nonempty m n k b).some with domainUses := [use] }
  have paid := (data.plan R).refines.2.2.2.1 use (show use ∈ [use] from List.mem_singleton_self _)
  obtain ⟨X⟩ := data.uniform_forward_anchors.targets R
  obtain ⟨I⟩ := data.independent_tests R X
  let t := I.family.test 0
  obtain ⟨u, ready, after⟩ := ((I.evaluation 0).coverage_ready.and
    (Filter.eventually_gt_atTop (t.workingAnchor - (data.plan R).working.backstep))).exists
  have room := t.root_ray_of_cut_lt K.firstBand K.firstBand_zero true after
  let G := t.geometry.room true K.firstBand
  have start : G.start < u := room.1
  have below : (u : ℂ) ∈ G.belowSide := by
    refine ⟨room, ?_⟩
    simp only [signedHeight, Complex.ofReal_im, mul_zero, Complex.ofReal_re]
    linarith [(G.collar_small u start).1, G.collar_positive u start,
      (G.ordered u start).2.1, G.side_positive u start]
  have reads : (u : ℂ) ∈ (I.evaluation 0).domain true (PacketLabel.leaf m 0) :=
    (I.evaluation 0).requested_domains use paid (Or.inr (Or.inr rfl))
      ⟨below, after.le, ready⟩
  obtain ⟨_,r,_⟩ := ((I.evaluation 0).raw true (PacketLabel.leaf m 0)).locally_represented _ reads
  exact ⟨r⟩

theorem no_law_of_trimmed : ¬ ComplexDatumLaw (trimmed K) := by
  intro law
  have demanded := needs_terminal (trimmed K) law.choose
  change Nonempty (nonterminal K true (PacketLabel.leaf m 0)).Representative at demanded
  rw [nonterminal,ite_eq_left (show (PacketLabel.leaf m 0).1.val = m from rfl)] at demanded
  exact Empty.elim demanded.some

theorem assembled_without_law {r : ℕ} (f : Fin r → RootExpression D)
    (γ : Fin r → Option (Space m)) (assembly : (RootExpression.assemble f γ).built K)
    (B : PacketRegimeWitness K) (frame : RootFrame D K) :
    let Z := trimmed K
    (RootExpression.assemble f γ).built Z ∧ RootFrame D Z ∧
    Z.realDomain = K.realDomain ∧ Z.realFunction = K.realFunction ∧
    Z.tree.array = K.tree.array ∧ (∃ W : PacketRegimeWitness Z, W.point = B.point) ∧
    ¬ ComplexDatumLaw Z := by
  refine ⟨?_,frame,rfl,rfl,rfl,?_,no_law_of_trimmed K⟩
  · rw [RootExpression.assemble,RootExpression.built] at assembly ⊢
    exact assembly
  · exact ⟨⟨B.point,B.admissible,B.ordinary_converges,B.flag,B.flag_saturated,
      B.flag_scale,B.flag_background⟩,rfl⟩

#print axioms needs_terminal
#print axioms no_law_of_trimmed
#print axioms assembled_without_law


open Hilbert16.EliminationCharts

theorem excluded {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
    (source : RootCertificate P A) (S : FlagSaturation (packetOrdinaryFlag P.core A))
    (free : Fin k ↪o Fin S.freeCount) {U : Type} (erase : Fin (m+1) → U → T)
    (Q : PacketCore U S.signature S.ordinaryCount S.flag.ordinaryLimit) :
    ¬ Refinement.Test source S free erase (trimmed Q) := by
  intro valid
  obtain ⟨_, _, _, _, _, rebuilt⟩ := valid.2.2.2.2.2.2.2
  obtain ⟨_, _, _, _, _, _, _, rooms, _⟩ := rebuilt
  exact no_law_of_trimmed Q rooms.uniform.law

#print axioms excluded

end Hilbert16.CleanRoom.Tools.TrimmedTest
