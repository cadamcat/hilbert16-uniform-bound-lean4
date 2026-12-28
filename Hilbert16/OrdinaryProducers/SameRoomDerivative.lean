import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.DerivativeCenter.LastOrdinaryJet
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.OrdinaryJetPacketData
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Differentiation
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.OrdinaryCoordinateTuples
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenters.PacketDomains
import Hilbert16.IndependentDerivatives.Assembly
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.OrdinaryProducers.DifferentiatedLimit
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe
/-!
# One real derivative on the original packet room

An independent derivative packet in the last ordinary direction has the
ambient jet of the original field as its real value, once that value is
real and the derivative keeps the original real room. The ordinary limit
of that jet is the ambient jet of the original limit.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCenters

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The real space sits in the complex space coordinatewise. -/
def realEmbedding (n : ℕ) : Space n →L[ℝ] ComplexSpace n :=
  ContinuousLinearMap.pi fun j =>
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj j)

theorem realEmbedding_apply (n : ℕ) (x : Space n) (j : Fin n) :
    realEmbedding n x j = (x j : ℂ) := rfl

theorem realEmbedding_eq_coe (n : ℕ) (x : Space n) :
    realEmbedding n x = fun j => (x j : ℂ) := by
  funext j
  rfl

theorem realEmbedding_single (n : ℕ) (i : Fin n) :
    realEmbedding n (Pi.single i (1 : ℝ)) = Pi.single i (1 : ℂ) := by
  ext j
  by_cases h : j = i
  · subst h
    simp [realEmbedding, Complex.ofRealCLM_apply]
  · simp [realEmbedding, h, Complex.ofRealCLM_apply]

/-- Representatives of one lifted function at one point have one value. -/
theorem representative_value_agreement {d : ℕ} {g : LiftedFunction Tag d}
    {lift : Tag} {x : ComplexSpace d} (r s : RepresentativeAt g lift x) :
    r.value = s.value :=
  g.overlap r.representative s.representative
    (r.same_lift.trans s.same_lift.symm) ⟨r.contains, s.contains⟩

/-- Equal lifted functions and equal lifts give equal representative values. -/
theorem representative_value_cast {d : ℕ}
    {g g' : LiftedFunction Tag d} (hg : g = g')
    {lift lift' : Tag} (hl : lift = lift') {z : ComplexSpace d}
    (r : RepresentativeAt g lift z) (s : RepresentativeAt g' lift' z) :
    r.value = s.value := by
  subst hg
  subst hl
  exact representative_value_agreement r s

/-- A derivative packet that keeps the free domain is on the same flag as
its source. The real room of the derivative is the smaller one. -/
theorem samePacketFlag_of_restriction (P Q : RealPacketField Tag F n b)
    (R : PacketRestriction P.core Q.core)
    (hfree : Q.core.freeDomain = P.core.freeDomain) : SamePacketFlag P Q := by
  have hne : Q.core.freeDomain.Nonempty := by
    rw [hfree]
    exact freeDomain_nonempty_of_witness P.data.regime
  refine {
    ordinary_subset := ordinary_subset_of_real_subset hne R.real_subset
    free_eq := hfree
    domain_subset := R.real_subset
    background_atlas := R.backgroundAtlas
    background := R.background
    logarithm := R.logarithm
    lift := fun x _ => congrFun R.lift x
    scale := ?_ }
  intro x hxQ
  funext i
  have hxP : x ∈ P.core.realDomain := R.real_subset hxQ
  rw [RealPacketField.scale_eq_realScale Q hxQ i,
    RealPacketField.scale_eq_realScale P hxP i,
    Q.core.realScale_identity x hxQ i, P.core.realScale_identity x hxP i]
  congr 1
  apply congrArg Complex.re
  have hband : Q.core.firstBand = P.core.firstBand := by
    apply Fin.ext
    rw [Q.core.firstBand_zero, P.core.firstBand_zero]
  have hfun : Q.core.logarithm true Q.core.firstBand i =
      P.core.logarithm true P.core.firstBand i := by
    rw [hband, R.logarithm]
  exact representative_value_cast hfun (congrFun R.lift x)
    (Q.core.realLogarithm x hxQ i) (P.core.realLogarithm x hxP i)

/-- Differentiating along the real embedding is the complex directional
derivative in that real coordinate. -/
theorem fderiv_realEmbedding_apply {n : ℕ} {f : ComplexSpace n → ℂ}
    {g : Space n → ℂ} {x : Space n} {i : Fin n}
    (hf : DifferentiableAt ℝ f (realEmbedding n x))
    (heq : g =ᶠ[𝓝 x] fun y => f (realEmbedding n y)) :
    fderiv ℝ g x (Pi.single i (1 : ℝ)) =
      fderiv ℝ f (realEmbedding n x) (Pi.single i (1 : ℂ)) := by
  have hcomp := hf.hasFDerivAt.comp x (realEmbedding n).hasFDerivAt
  have hfun : (fun y => f (realEmbedding n y)) = f ∘ realEmbedding n := rfl
  rw [heq.fderiv_eq, hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    realEmbedding_single]

/-- The real central value of one real ordinary derivative is the ambient
jet of the original real field. -/
theorem derivative_realFunction_ambientJet
    (P : RealPacketField Tag F n b) (S : OwningDerivativeSymbols P.core)
    (j : Fin (n + k)) (I : IndependentDerivativePacket P.core S (j, false))
    {x : Space (n + k)} (hx : x ∈ I.core.realDomain)
    (hxP : x ∈ P.core.realDomain) :
    I.core.realFunction x = (ambientJet [j] P.value x : ℂ) := by
  let z : ComplexSpace (n + k) := fun t => (x t : ℂ)
  have hz : z = realEmbedding (n + k) x := by
    funext t
    rfl
  let rc := I.core.realCentral x hx
  obtain ⟨W, r', hWopen, hzW, _, htag, hWdom, heqOn⟩ :=
    I.actual rc.representative z rc.contains
  have hcentral : I.core.realFunction x =
      complexIndependentJet [(j, false)] (P.core.central.value r') z := by
    have hval : I.core.realFunction x = rc.value :=
      (I.core.realFunction_identity x hx).symm
    have hpoint : rc.value =
        I.core.central.value rc.representative z := rfl
    rw [hval, hpoint]
    exact heqOn hzW
  have htagP : P.core.central.tag r' = P.core.realLift x := by
    rw [htag, rc.same_lift, congrFun I.restriction.lift x]
  have hagree : (fun y => P.core.central.value r' (realEmbedding (n + k) y)) =ᶠ[𝓝 x]
      fun y => (P.value y : ℂ) := by
    obtain ⟨U, hUopen, hxU, hU⟩ := P.core.realLift_locally_fixed x hxP
    have hpre : realEmbedding (n + k) ⁻¹' W ∈ 𝓝 x :=
      (realEmbedding (n + k)).continuous.tendsto x (hWopen.mem_nhds (by simpa [hz] using hzW))
    filter_upwards [hpre, hUopen.mem_nhds hxU] with y hyW hyU
    have hy : y ∈ P.core.realDomain := (hU y hyU).1
    have hlift : P.core.realLift y = P.core.realLift x := (hU y hyU).2
    let s := P.core.realCentral y hy
    have htag' : P.core.central.tag r' = P.core.central.tag s.representative := by
      rw [htagP, s.same_lift, hlift]
    have hpoint : realEmbedding (n + k) y = fun t => (y t : ℂ) := by
      funext t
      rfl
    have hmem : realEmbedding (n + k) y ∈
        P.core.central.domain r' ∩ P.core.central.domain s.representative := by
      refine ⟨hWdom hyW, ?_⟩
      simpa [hpoint] using s.contains
    have hov := P.core.central.overlap r' s.representative htag' hmem
    rw [hov, hpoint]
    have hsval : s.value =
        P.core.central.value s.representative (fun t => (y t : ℂ)) := rfl
    rw [← hsval]
    exact P.actual y hy
  have hdiff : DifferentiableAt ℝ (P.core.central.value r') z := by
    have hnhds : P.core.central.domain r' ∈ 𝓝 z :=
      Filter.mem_of_superset (hWopen.mem_nhds hzW) hWdom
    exact ((P.core.central.smooth r').contDiffAt hnhds).differentiableAt (by decide)
  have hjet : complexIndependentJet [(j, false)] (P.core.central.value r') z =
      fderiv ℝ (P.core.central.value r') z (Pi.single j (1 : ℂ)) := by
    simp [complexIndependentJet]
  have hchain := fderiv_realEmbedding_apply (i := j)
    (by simpa [hz] using hdiff) hagree.symm
  have hreal : fderiv ℝ (fun y => (P.value y : ℂ)) x (Pi.single j (1 : ℝ)) =
      (ambientJet [j] P.value x : ℂ) := by
    have hcomp : (fun y => (P.value y : ℂ)) =
        (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ P.value := by
      funext y
      exact (Complex.ofRealCLM_apply (P.value y)).symm
    have hder := ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).hasFDerivAt.comp x
      ((P.analytic x hxP).differentiableAt.hasFDerivAt)).fderiv
    rw [hcomp, hder, ContinuousLinearMap.comp_apply]
    simp [ambientJet, Complex.ofRealCLM_apply]
  rw [hcentral, hjet, hz, ← hchain, hreal]

/-- One last ordinary derivative, realized on the derivative packet and on
the original real room, is an ordinary jet packet of order one. The room
hypothesis is the same-room requirement: the derivative core does not
shrink the original real domain. Positivity is the frozen packet hypothesis.
The output is selected with the retained owning symbols of the original field.
Source: 04-calculus.tex:356–402; 05-elimination.tex:710–724. -/
theorem ordinaryJetPacket_one_real_derivative
    (P : RealPacketField Tag F (n + 1) 0) (limit : OrdinaryPacketLimit P)
    (positive : P.Positive) (A : PacketRegimeWitness P.core)
    (S : OwningDerivativeSymbols P.core)
    (I : IndependentDerivativePacket P.core S (Fin.castAdd k (Fin.last n), false))
    (hroom : P.core.realDomain ⊆ I.core.realDomain) :
    Nonempty (OrdinaryJetPacket P limit A 1) := by
  let symbols := Hilbert16.RetestCompatibility.DerivativePassive.retainedSymbols P.core P.data
  let packet := (Hilbert16.Blueprint.Packages.packet_independent_differentiation_retained
    P.core P.data (Fin.castAdd k (Fin.last n), false)).choose
  have room : P.core.realDomain ⊆ packet.core.realDomain := packet.room
  have hjet : ∀ x ∈ packet.core.realDomain, packet.core.realFunction x =
      (ambientJet [Fin.castAdd k (Fin.last n)] P.value x : ℂ) :=
    fun x hx => derivative_realFunction_ambientJet P symbols _ packet hx (packet.restriction.real_subset hx)
  have hreal : ∀ x ∈ packet.core.realDomain, (packet.core.realFunction x).im = 0 := by
    intro x hx
    rw [hjet x hx]
    exact Complex.ofReal_im _
  let Q : RealPacketField Tag F (n + 1) 0 :=
    RealPacketField.ofCore packet.core packet.data hreal
  have hflag : SamePacketFlag P Q :=
    samePacketFlag_of_restriction P Q packet.restriction packet.free_domain
  have hvalue : ∀ x ∈ P.core.realDomain, Q.value x =
      ambientJet [Fin.castAdd k (Fin.last n)] P.value x := by
    intro x hx
    have hxQ : x ∈ packet.core.realDomain := room hx
    simpa [lastOrdinaryJet] using
      (RealPacketField.ofCore_value (real := hreal) (actual := hjet) (f :=
        ambientJet [Fin.castAdd k (Fin.last n)] P.value) hxQ)
  have hvalue' : ∀ x ∈ P.core.realDomain, Q.value x =
      lastOrdinaryJet 1 P.value x := by
    intro x hx
    unfold lastOrdinaryJet
    rw [show List.replicate 1 (Fin.castAdd k (Fin.last n)) =
      [Fin.castAdd k (Fin.last n)] from rfl]
    exact hvalue x hx
  obtain ⟨L, hL⟩ := differentiated_ordinary_limit P limit positive symbols (Fin.last n) packet Q
    rfl hflag room hvalue
  have hLjet : L.value =
      ambientJet (List.replicate 1 (Fin.last n)) limit.value := by
    rw [hL]
    rfl
  exact ⟨{
    base := P
    base_positive := positive
    base_flag := samePacketFlag_identity P
    restriction := {
      backgroundAtlas := rfl
      background := rfl
      logarithm := rfl
      lift := rfl
      real_subset := Subset.rfl
      cofinal := fun R => ⟨R, R.refines_refl, fun T =>
        Eventually.of_forall T.point_admissible⟩ }
    inclusion := (AnchoredPacketMap.identity P A).toRealPacketMap
    inclusion_formula := fun _ => rfl
    baseLimit := limit
    base_limit := EventuallyEq.rfl
    derivative := Q
    derivative_positive := packet.positive positive
    derivative_flag := hflag
    derivative_room := room
    derivative_value := hvalue'
    derivativeLimit := L
    derivative_limit := EventuallyEq.of_eq hLjet
    base_recipe := fun source => source
    derivative_recipe := fun source => .derivative symbols rfl (Fin.last n) packet rfl HEq.rfl source
    anchors := A
    subsequence := id
    strictMono := strictMono_id
    exact_hit := fun _ => rfl
    subsequence_tail := ⟨0, fun _ => rfl⟩
  }⟩

#print axioms realEmbedding_single
#print axioms samePacketFlag_of_restriction
#print axioms derivative_realFunction_ambientJet
#print axioms ordinaryJetPacket_one_real_derivative

end Hilbert16.OrdinaryProducers
