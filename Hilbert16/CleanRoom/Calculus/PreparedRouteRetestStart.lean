import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRetest
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The initial position of a prepared saturated retest -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

variable (positive : P.Positive)
  (recorded : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
  (ready : PreparedRawReady (@later m n k b) (fun _ : Fin 1 => prepareUniform P source.1.uniform))
  (S : FlagSaturation (packetOrdinaryFlag P.core A)) (free : Fin k ↪o Fin S.freeCount)
  (eligible : FloorPlan.eligible S free) (ok : (Refinement.retest source S free).isSome)
  (retested : PreparedRawReady (@later S.scaleCount S.ordinaryCount S.freeCount S.flag.ordinaryLimit)
    (fun _ : Fin 1 => Refinement.field source S free ok))

private abbrev initial : PreparedEndpoint later source :=
  (PreparedChain.start (Origin.initial positive recorded) rfl ready).endpoint

private abbrev expanded : PreparedEndpoint later source :=
  (PreparedChain.start (Origin.expanded positive S free eligible ok) rfl retested).endpoint

/-- The retained ordinary coordinates converge to their original
limiting values. Source: `02-flags.tex:94–130`. -/
theorem prepared_retest_ordinary_limit (j : Fin n) : S.flag.ordinaryLimit (S.retainedOrdinary j) = b j := by
  have limit := tendsto_pi_nhds.mp S.flag.ordinary_converges (S.retainedOrdinary j)
  have old := (tendsto_pi_nhds.mp A.ordinary_converges j).comp S.strictMono.tendsto_atTop
  exact tendsto_nhds_unique (limit.congr fun a => S.retained_values a j) old

/-- Read both signed terminal arrays of the actual test with the
ordinary germ pullback. Source: `04-calculus.tex:1107–1137`. -/
theorem prepared_retest_terminal_germs {Tag' : Type} (C : PacketAtlas T F n b)
    (D : PacketAtlas Tag' S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (terminal : Refinement.Terminal S C D) :
    let L := Refinement.ordinary S
    let pull := ComplexOrdinaryGerm.pullback L (L.analyticAt _) (funext (prepared_retest_ordinary_limit S))
    (∀ side μ, (D.tree.array side).coeff (raiseExponent S.oldNode μ) = pull ((C.tree.array side).coeff μ)) ∧
      ∀ side ν, ν ∉ range (raiseExponent S.oldNode) → (D.tree.array side).coeff ν = 0 := by
  intro L pull
  constructor
  · intro sign μ
    let g := (C.tree.array sign).coeff μ
    apply Subtype.ext
    change ((D.tree.array sign).coeff (raiseExponent S.oldNode μ)).val = (pull g).val
    have pullback : (pull g).val =
        ((Quotient.out g.val ∘ Refinement.ordinary S) : Germ (𝓝 S.flag.ordinaryLimit) ℂ) := by
      let Z := Refinement.ordinary S
      have hit : Z S.flag.ordinaryLimit = b := funext (prepared_retest_ordinary_limit S)
      have tends := Z.continuous.tendsto S.flag.ordinaryLimit
      rw [hit] at tends
      change g.val.compTendsto Z tends = _
      conv_lhs => rw [← Quotient.out_eq g.val]
      exact Germ.coe_compTendsto _ _
    rw [pullback]
    have h := terminal.1 sign (exponentCoordinates m μ)
    dsimp only at h
    have eq := congrArg (fun e : FlagExponent m => (C.tree.array sign).coeff e)
      (exponentOfCoordinates_coordinates m μ)
    exact h.trans (congrArg
      (fun f : ComplexOrdinaryGerm b => ((Quotient.out f.val ∘ Refinement.ordinary S) :
        Germ (𝓝 S.flag.ordinaryLimit) ℂ)) eq)
  · intro sign ν fresh
    obtain ⟨z, outside, nonzero⟩ : ∃ z, z ∉ range S.oldNode ∧ exponentCoordinates S.scaleCount ν z ≠ 0 := by
      by_contra! h
      obtain ⟨μ, hμ⟩ := raiseExponent_of_supported S.oldNode ν h
      exact fresh ⟨μ, hμ⟩
    have h := terminal.2 sign (exponentCoordinates S.scaleCount ν) z outside nonzero
    exact (congrArg (fun e : FlagExponent S.scaleCount => (D.tree.array sign).coeff e)
      (exponentOfCoordinates_coordinates S.scaleCount ν).symm).trans h

private theorem common_of_domain {U V : PreparedEndpoint later source} (R : PreparedRetention U V)
    (domain : ∀ x ∈ (V.slots 0).core.realDomain, R.AtPoint x) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
      ∀ x, dist (V.field.ordinaryInput x) V.b < r →
        dist (V.field.freeInput x) (V.field.freeInput (V.anchors.point a)) < ε → R.AtPoint x := by
  let C := (V.slots 0).core
  obtain ⟨r, hr, ordinary⟩ := Metric.mem_nhds_iff.mp
    (C.ordinaryDomain_open.mem_nhds C.ordinary_contains)
  refine ⟨r, hr, Eventually.of_forall fun a => ?_⟩
  obtain ⟨ε, hε, freeRoom⟩ := Metric.mem_nhds_iff.mp
    (C.freeDomain_open.mem_nhds ((C.real_domain_product _).mp (V.anchors.admissible a)).2)
  exact ⟨ε, hε, fun x ord freeNear => domain x
    ((C.real_domain_product x).mpr ⟨ordinary (mem_ball.mpr ord), freeRoom (mem_ball.mpr freeNear)⟩)⟩

/-- The two prepared singleton records retain the original coordinate,
scale and scalar names at the start of the replay.
Source: `04-calculus.tex:1107–1137`; `05-elimination.tex:233–239`. -/
def preparedRootRetention :
    PreparedRetention (initial positive recorded ready) (expanded positive S free eligible ok retested) where
  node := S.oldNode
  free := free
  ordinary := S.retainedOrdinary
  slot := (OrderIso.refl _).toOrderEmbedding
  zero := rfl
  base := prepared_retest_ordinary_limit S
  original _ := rfl
  originalFree _ := rfl
  freeNode := eligible.1
  dependent := S.old_dependent
  coefficients := S.old_coefficient
  unused := S.no_new_old_terms

/-- The selected prepared origin and its retested origin agree on the
common real room, on the clock, and in the retained formal coefficients.
The history comparison starts with both literal zero-length prefixes.
Source: `04-calculus.tex:1107–1137`; `05-elimination.tex:233–239,254–269`. -/
theorem preparedRootRetention_chronological :
    (preparedRootRetention positive recorded ready S free eligible ok retested).Chronological
      (Refinement.clock source S free ok) := by
  let R := preparedRootRetention positive recorded ready S free eligible ok retested
  have test := Refinement.tested source S free ok
  refine ⟨⟨Refinement.clock_strict source S free ok,
    Eventually.of_forall (Refinement.hit source S free ok), Eventually.of_forall (fun _ => rfl), ?_, ?_⟩,
    ⟨eligible.2.2.1, eligible.2.2.2.1⟩, 0, Nat.zero_le _, fun h => (Nat.zero_ne_one h).elim, List.Forall₂.nil⟩
  · apply common_of_domain
    intro x hx
    obtain ⟨prior, _, actual, scale⟩ := test.2.2.1 x hx
    refine ⟨hx, prior, rfl, fun i => ?_, fun _ => ?_⟩
    · exact (congrFun (RealPacketField.scale_eq_real (Refinement.field source S free ok) x hx)
        (S.oldNode i)).trans (scale i).1
    · exact (congrArg Complex.re actual).trans (Complex.ofReal_re _)
  · intro j
    exact prepared_retest_terminal_germs S _ _ test.2.2.2.1.1

#print axioms preparedRootRetention_chronological

section Retested

open Hilbert16.OneRateLayers

variable {C : RealFlagCoordinates F n b} {flag : T = FlagLift F}
  {e : Joint.Presented T C}
  (selected : Joint.PreparedTested (P := P) (A := A) flag e S free)

private abbrev testedStart : PreparedEndpoint later source :=
  (PreparedChain.startRetested (source := source) (.ofTest eligible selected)
    (selected.ready (@later _ _ _ _))).endpoint

/-- The native selected test determines both the retested initial
field and the retained names of its original inputs. Source:
`04-calculus.tex:1107–1137`; `05-elimination.tex:233–239`. -/
def preparedSelectedRootRetention :
    PreparedRetention (initial (source := source) positive recorded ready)
      (testedStart (later := later) (source := source) S free eligible selected) where
  node := S.oldNode
  free := free
  ordinary := S.retainedOrdinary
  slot := (OrderIso.refl _).toOrderEmbedding
  zero := rfl
  base := prepared_retest_ordinary_limit S
  original _ := rfl
  originalFree _ := rfl
  freeNode := eligible.1
  dependent := S.old_dependent
  coefficients := S.old_coefficient
  unused := S.no_new_old_terms

/-- Start the synchronized replay at the native prepared test. Its
actual old hits, field and retained arrays use that single selected
test. Source: `04-calculus.tex:1107–1137`; `05-elimination.tex:233–269`. -/
theorem preparedSelectedRootRetention_chronological :
    (preparedSelectedRootRetention (source := source) positive recorded ready S free eligible selected).Chronological
      selected.anchorMap.subsequence := by
  refine ⟨⟨selected.anchorMap.strictMono, Eventually.of_forall selected.anchorMap.exact_hit,
    Eventually.of_forall (fun _ => rfl), ?_, fun _ => ?_⟩,
    ⟨eligible.2.2.1, eligible.2.2.2.1⟩, 0, Nat.zero_le _,
    fun h => (Nat.zero_ne_one h).elim, List.Forall₂.nil⟩
  · apply common_of_domain
    intro x hx
    exact ⟨hx, selected.anchorMap.admissible x hx, rfl,
      selected.anchorMap.current_scale x hx, fun _ => selected.anchorMap.actual_pullback x hx⟩
  · exact prepared_retest_terminal_germs S _ _ selected.tested.2.2.property.2.2.2.1.1

#print axioms preparedSelectedRootRetention_chronological

/-- The selected native root test also retains both signed arrays in
every original dependent background. This is the background comparison
used when the first paired regular solve is reached.
Source: `04-calculus.tex:1107–1137`; `05-elimination.tex:233–239`. -/
theorem preparedSelectedRootRetention_backgrounds :
    (preparedSelectedRootRetention (source := source) positive recorded ready S free eligible selected).BackgroundArrays := by
  intro i _
  exact prepared_retest_terminal_germs S _ _ (selected.tested.2.2.property.2.2.2.2.1 i)

#print axioms preparedSelectedRootRetention_backgrounds

end Retested

end Hilbert16.CleanRoom.Route
