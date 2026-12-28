import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.OrdinaryPromotion
/-! # Constructing a floor by promoting its numerical values -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPromotion

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences

variable {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
  (δ : NumericalWidth)

/-- Include the numerical floor among the bounded coordinates
before promotion. Source: `02-flags.tex:94–105,159–188`,
`05-elimination.tex:593–605,836–845`. -/
def withFloor := addOrdinary A δ.value 0 δ.tends_zero

theorem promote (sat : Saturated A.sequence) :
    Nonempty (OrdinaryPromotion (withFloor A δ) (Fin.last n) true) := by
  refine ordinary_promotion (withFloor A δ) sat _ _ ?_ ?_
  · simpa only [withFloor, addOrdinary, Fin.snoc_last] using δ.tends_zero
  · intro a
    simpa [withFloor, addOrdinary, lateralSign] using δ.positive a

variable (R : OrdinaryPromotion (withFloor A δ) (Fin.last n) true)

def residualValue (a : ℕ) := R.residualLinear (R.flag.ordinary a) + R.residualConstant

def constant := R.residualLinear R.flag.ordinaryLimit + R.residualConstant

/-- Only the new backgrounds and the affine remainder are needed
as bounded arguments. Their coordinates are centered at zero. -/
def bounded (a : ℕ) : Space (R.scaleCount + 1) :=
  Fin.snoc (R.flag.sequence.background a - R.flag.sequence.backgroundLimit)
    (residualValue A δ R a - constant A δ R)

theorem bounded_zero : Tendsto (bounded A δ R) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have t : Tendsto (residualValue A δ R) atTop (𝓝 (constant A δ R)) :=
      ((R.residualLinear.continuous.tendsto _).comp R.flag.ordinary_converges).add
        tendsto_const_nhds
    simpa only [bounded, Fin.snoc_last, Pi.zero_apply, sub_self] using
      t.sub (tendsto_const_nhds (x := constant A δ R))
  · have t := tendsto_pi_nhds.mp R.flag.sequence.background_converges j
    simpa only [bounded, Fin.snoc_castSucc, Pi.sub_apply, Pi.zero_apply, sub_self] using
      t.sub (tendsto_const_nhds (x := R.flag.sequence.backgroundLimit j))

def retained : Fin n ↪ Fin ((R.scaleCount + 1) + n) :=
  ⟨Fin.natAdd _, by intro i j h; apply Fin.ext; simpa using congrArg Fin.val h⟩

def backgroundSlot (i : Fin R.scaleCount) : Fin ((R.scaleCount + 1) + n) :=
  Fin.castAdd n i.castSucc

def remainderSlot : Fin ((R.scaleCount + 1) + n) :=
  Fin.castAdd n (Fin.last R.scaleCount)

def ord (a : ℕ) : Space ((R.scaleCount + 1) + n) :=
  Fin.append (bounded A δ R a) (A.ordinary (R.subsequence a))

def limit : Space ((R.scaleCount + 1) + n) :=
  Fin.append 0 A.ordinaryLimit

theorem ord_limit : Tendsto (ord A δ R) atTop (𝓝 (limit A δ R)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [ord, limit, Fin.append_left] using tendsto_pi_nhds.mp (bounded_zero A δ R) j
  · simpa only [ord, limit, Fin.append_right, Function.comp_apply] using
      tendsto_pi_nhds.mp (A.ordinary_converges.comp R.strictMono.tendsto_atTop) j

def recoverBackground (i : Fin R.scaleCount) (x : Space ((R.scaleCount + 1) + n)) : ℝ :=
  x (backgroundSlot A δ R i) + R.flag.sequence.backgroundLimit i

theorem background_at (a : ℕ) (i : Fin R.scaleCount) :
    recoverBackground A δ R i (ord A δ R a) = R.flag.sequence.background a i := by
  simp [recoverBackground, ord, backgroundSlot, bounded]

open Classical in
/-- At the new nodes use the independent ordinary copies of their
backgrounds. At the old nodes retain the previous chart's actual
functions of all the original inputs. -/
def expandedFlag : OrdinaryFlag R.signature ((R.scaleCount + 1) + n) := by
  let project := coordinatePullback (retained A δ R) R.oldNode
  have projection (a : ℕ) :
      project (Fin.append (ord A δ R a) (R.flag.sequence.scale a)) =
        Fin.append (A.ordinary (R.subsequence a)) (A.sequence.scale (R.subsequence a)) := by
    unfold project
    rw [coordinatePullback_append]
    congr 1
    · funext i
      exact Fin.append_right _ _ _
    · funext j
      exact R.old_scale a j
  refine {
    sequence := R.flag.sequence
    ordinary := ord A δ R
    ordinaryLimit := limit A δ R
    ordinary_converges := ord_limit A δ R
    chart := project ⁻¹' A.chart
    chart_open := A.chart_open.preimage project.continuous
    selected_inside := ?_
    backgroundValue := fun i =>
      if h : i ∈ range R.oldNode then A.backgroundValue h.choose ∘ project
      else fun x => recoverBackground A δ R i (fun j => x (Fin.castAdd R.scaleCount j))
    background_analytic := ?_
    background_identity := ?_ }
  · intro a
    rw [mem_preimage, projection]
    exact A.selected_inside _
  · intro i x hx
    split
    · exact (A.background_analytic _ (project x) hx).comp (project.analyticAt x)
    · exact ((ContinuousLinearMap.proj _ : Space _ →L[ℝ] ℝ).analyticAt x).add analyticAt_const
  · intro a i dep
    split
    · rename_i h
      have old : h.choose ∉ range F.freeNode := fun free =>
        dep (h.choose_spec ▸ R.old_free h.choose free)
      rw [Function.comp_apply, projection, ← A.background_identity _ _ old]
      exact (congrArg (R.flag.sequence.background a) h.choose_spec.symm).trans
        (R.old_background a _ old)
    · simpa only [Fin.append_left] using (background_at A δ R a i).symm

end Hilbert16.CleanRoom.FloorPromotion
