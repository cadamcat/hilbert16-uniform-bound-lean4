import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.EntireFreePath
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.SampledPacketTimeJets
import Hilbert16.CleanRoom.Calculus.SquarePointReads
import Hilbert16.CleanRoom.Calculus.SquareRealReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.Retest.FormalArray
/-! # The real square equation on the closed forward ray

The estimates at far real points pass to the first column of the worked ray, where no earlier column of
the ray is available. The free coordinates, the logarithms and the rates are continuous there, and a raised
threshold keeps the readiness on a neighbourhood.
Source: `02-flags.tex:288–336`; `04-calculus.tex:46–77,540–605,675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.ImplicitRoots Hilbert16.TerminalModels
open scoped Topology ContDiff

/-- Put the unknown coordinates of an input of the old chart last. -/
def squarePlace (n k q : ℕ) (y : Space ((n + q) + k)) : Space ((n + k) + q) :=
  Fin.append (Fin.append (fun i : Fin n => y (Fin.castAdd k (Fin.castAdd q i))) fun i : Fin k => y (Fin.natAdd (n + q) i))
    fun i : Fin q => y (Fin.castAdd k (Fin.natAdd n i))

section Place

variable {n k q : ℕ}

theorem squareRealProjection_place (y : Space ((n + q) + k)) :
    squareRealProjection n k q (squarePlace n k q y) = y := by
  rw [squarePlace, squareRealProjection_append]
  funext i
  refine Fin.addCases (Fin.addCases (fun j => ?_) (fun j => ?_)) (fun j => ?_) i <;>
    simp only [realOrdinaryGraphInput, packetOrdinaryInput, packetFreeInput, Fin.append_left, Fin.append_right]

theorem squarePlace_projection (z : Space ((n + k) + q)) :
    squarePlace n k q (squareRealProjection n k q z) = z := by
  funext i
  refine Fin.addCases (Fin.addCases (fun j => ?_) (fun j => ?_)) (fun j => ?_) i <;>
    simp only [squarePlace, squareRealProjection, coordinateSelector_apply, Fin.append_left, Fin.append_right,
      Fin.addCases_left, Fin.addCases_right]

theorem squarePlace_continuous : Continuous (squarePlace n k q) := by
  refine continuous_pi fun i => ?_
  refine Fin.addCases (Fin.addCases (fun j => ?_) (fun j => ?_)) (fun j => ?_) i <;>
    simp only [squarePlace, Fin.append_left, Fin.append_right] <;> fun_prop

end Place

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- The estimates at a real point are closed conditions inside the common room. -/
theorem SquareRealRead.of_limit {S : RealSquarePacketSystem P} {d : ℕ} {M weight ε : ℝ}
    {x : ComplexSpace (n + q)} {l : Filter ℝ} [NeBot l] {z : ℝ → Space ((n + k) + q)} {logs : ℝ → Fin k → ℝ}
    {z₀ : Space ((n + k) + q)} {logs₀ : Fin k → ℝ} (room : z₀ ∈ squareRealDomain S)
    (points : Tendsto z l (𝓝 z₀)) (clocks : ∀ j, Tendsto (fun s => logs s j) l (𝓝 (logs₀ j)))
    (h : ∀ᶠ s in l, SquareRealRead S d M weight ε (z s) (logs s) x) :
    SquareRealRead S d M weight ε z₀ logs₀ x := by
  have smooth : ContDiffAt ℝ ∞ S.equation z₀ := (squareRealEquation_analytic S z₀ room).contDiffAt
  have jets {a : ℕ} (word : Fin a → Fin ((n + k) + q)) :
      Tendsto (fun s => ‖iteratedFDeriv ℝ a S.equation (z s) (fun j => (realFrame ((n + k) + q)).vec (word j))‖) l
        (𝓝 ‖iteratedFDeriv ℝ a S.equation z₀ (fun j => (realFrame ((n + k) + q)).vec (word j))‖) := by
    have continuous : ContinuousAt (iteratedFDeriv ℝ a S.equation) z₀ :=
      smooth.continuousAt_iteratedFDeriv (by exact_mod_cast le_top)
    let read := ContinuousMultilinearMap.apply ℝ (fun _ : Fin a => Space ((n + k) + q)) (Space q)
      (fun j => (realFrame ((n + k) + q)).vec (word j))
    exact ((read.continuous.tendsto _).comp (continuous.tendsto.comp points)).norm
  refine ⟨room, fun c => ?_, fun a low word ordinary => ?_, fun a low word j uses first => ?_⟩
  · have value : Tendsto (fun s => ‖(S.equation (z s) c : ℂ) - ((P.equation c).coefficient true 0).value x‖) l
        (𝓝 ‖(S.equation z₀ c : ℂ) - ((P.equation c).coefficient true 0).value x‖) := by
      have scalar := ((continuous_apply c).tendsto _).comp (smooth.continuousAt.tendsto.comp points)
      exact (((Complex.continuous_ofReal.tendsto _).comp scalar).sub_const _).norm
    exact le_of_tendsto value (h.mono fun s read => read.value c)
  · exact le_of_tendsto (jets word) (h.mono fun s read => read.ordinary a low word ordinary)
  · have clock := (Real.continuous_exp.tendsto _).comp ((clocks j).const_mul weight)
    exact le_of_tendsto (clock.mul (jets word)) (h.mono fun s read => read.free a low word j uses first)

/-- The real square equation is read at every far column of the tuned paths of a family, explicit from their working
starts, a lead past a lower end beyond the cut, where a threshold fixed with the family is ready and from one unit before which the free inputs stay in the
room, over one ordinary neighbourhood; the column itself may be the first one of the free room.
Source: `04-calculus.tex:46–77,197–241,540–605,675–687`. -/
theorem closedPointReads (S : RealSquarePacketSystem P) {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} (large : 2 < power) (serves : ServesFrame S.context mark order power)
    (slow : SlowBackgrounds S.context) (anchors : PacketRegimeWitness C₀)
    (laws : ∀ c, AngularChartLaw (S.tuple.core c) S.context power mark) (d : ℕ) :
    ∃ (N : Set (Space (n + q))) (jets : ℕ), IsOpen N ∧ Fin.append b u ∈ N ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
        (A : ControlledPacketTests F b₁ R₁ ι),
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder →
        (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∃ (start : RateThreshold m) (M : ℝ) (lead : ℝ → ℝ → ℝ), CommonFar A start ∧ 0 < M ∧
          (∀ weight ε, 0 ≤ lead weight ε) ∧
        ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
          ∀ i (lower t : ℝ), (A.test i).workingAnchor - R₁.backstep < lower →
            FreeRay S.context (A.test i).path (lower - 1) → start.Ready (A.test i).path lower →
            lower + lead weight ε < t →
            pathFreePoint (A.test i).path t ∈ S.context.freeDomain → far.Ready (A.test i).path t →
            ∀ v ∈ N, ∀ z : Space ((n + k) + q),
              squareRealProjection n k q z = Fin.append v (pathFreePoint (A.test i).path t) →
              SquareRealRead S d M weight ε z (fun l => (A.test i).path.referenceLog (F.freeNode l) t)
                (Blueprint.complexify v) := by
  obtain ⟨N₀, jets, opened, inside, reads⟩ := squarePointReads S large serves slow anchors laws d
  let N := N₀ ∩ (S.context.ordinaryDomain ∩ ⋂ c, (S.tuple.core c).ordinaryDomain)
  refine ⟨N, jets, opened.inter (S.context.ordinaryDomain_open.inter
      (isOpen_iInter_of_finite fun c => (S.tuple.core c).ordinaryDomain_open)),
    ⟨inside, S.context.ordinary_contains, mem_iInter.mpr fun c => (S.tuple.core c).ordinary_contains⟩, ?_⟩
  intro n₁ b₁ R₁ ι A jetOrder taylorOrder tuned explicit
  obtain ⟨start, M, lead, commonStart, positive, lead0, small⟩ := reads A jetOrder taylorOrder tuned explicit
  refine ⟨start, M, lead, commonStart, positive, lead0, fun weight ε hε => ?_⟩
  obtain ⟨far, common, read⟩ := small weight ε hε
  refine ⟨far.raise, CommonFar.raise common, fun i lower t cut ray readyStart before free ready v hv z projection => ?_⟩
  let path := (A.test i).path
  have smooth : Continuous (pathFreePoint path) := (tuned i).follows.freePoint_contDiff.continuous
  have near := (RateThreshold.raise_near (fun e he => common e he) path ready).2
  let place (s : ℝ) := squarePlace n k q (Fin.append v (pathFreePoint path s))
  have here : place t = z := by
    change squarePlace n k q (Fin.append v (pathFreePoint path t)) = z
    rw [← projection, squarePlace_projection]
  have moving : Continuous place := by
    refine squarePlace_continuous.comp (continuous_pi fun j => ?_)
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa only [Fin.append_left] using continuous_const
    · simp only [Fin.append_right]
      exact (continuous_apply l).comp smooth
  have room : z ∈ squareRealDomain S := by
    change squareRealProjection n k q z ∈ S.context.realDomain ∩ ⋂ c, (S.tuple.core c).realDomain
    rw [projection]
    refine ⟨(S.context.real_domain_product _).mpr ⟨?_, ?_⟩, mem_iInter.mpr fun c =>
      ((S.tuple.core c).real_domain_product _).mpr ⟨?_, ?_⟩⟩
    · simpa only [Fin.append_left] using hv.2.1
    · simpa only [Fin.append_right] using free
    · simpa only [Fin.append_left] using mem_iInter.mp hv.2.2 c
    · have own := free
      rw [← S.tuple.free_domain c] at own
      simpa only [Fin.append_right] using own
  refine SquareRealRead.of_limit (l := 𝓝[>] t) (z := place)
    (logs := fun s l => path.referenceLog (F.freeNode l) s) room ?_ (fun l => ?_) ?_
  · rw [← here]
    exact (moving.tendsto t).mono_left nhdsWithin_le_nhds
  · exact ((path.referenceLog_smooth (F.freeNode l)).continuous.tendsto t).mono_left nhdsWithin_le_nhds
  · filter_upwards [nhdsWithin_le_nhds near, self_mem_nhdsWithin] with s later after
    exact read i lower s cut ray readyStart (before.trans after) later v hv.1 (place s) (squareRealProjection_place _)

#print axioms SquareRealRead.of_limit
#print axioms closedPointReads

end Hilbert16.CleanRoom
