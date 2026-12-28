import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
/-! # The original realization of an ambient primitive derivative -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PrimitiveTable.Realized

open Filter Set
open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.LocalElimination

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {L : PrimitiveTable model} {A : PrimitiveFlagMap model C} {word : List (Fin a)}
  {Tag : Type} {oldCore : PacketCore Tag F n b} (h : L.Realized A word oldCore)

def ownExtension : FlagChartExtension C := h.2.2.choose

def ownFreeDomain : Set (Space k) := h.2.2.choose_spec.choose

/-- Select the actual chart packet at the occurrence in the original
operand tree. The choice of extension and free room is made before
asking for an insertion. Source: `04-calculus.tex:90–122,1107–1144`,
`11-counting.tex:838–894`. -/
def originalPacket : ChartFramePacket A word h.ownExtension h.ownFreeDomain :=
  h.2.2.choose_spec.choose_spec.choose

def original : PacketCore (FlagLift F) F n b := h.originalPacket.core

/-- The ordinary neighbourhood of the base point to which the chart packet is cut at this occurrence. -/
def cutOrdinary : Set (Space n) := h.2.2.choose_spec.choose_spec.choose_spec.choose

/-- The domain of the free inputs to which the chart packet is cut at this occurrence. -/
def cutFree : Set (Space k) := h.2.2.choose_spec.choose_spec.choose_spec.choose_spec.choose

theorem cutInside : Inside h.original h.cutOrdinary h.cutFree :=
  h.2.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- The free room of the cut keeps a tail of every target sequence of the chart packet. -/
theorem cut_tails : PrimitiveTable.CutFreeTails h.original h.cutFree :=
  h.2.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1

/-- The operand at this occurrence is the chart packet cut to the two domains. -/
theorem original_core : HEq oldCore (recut h.original h.cutOrdinary h.cutFree h.cutInside) :=
  h.2.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1

theorem original_uniform : FullForwardData h.originalPacket.data :=
  h.2.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2

theorem original_array (tag : Tag = FlagLift F) :
    h.original.tree.array = L m n k F b C A word := by
  subst Tag
  have array := h.2.1
  rw [eq_of_heq h.original_core] at array
  exact array

theorem original_frame : RootFrame C h.original :=
  ⟨rfl,h.ownExtension,h.originalPacket.regular,heq_of_eq h.originalPacket.logarithm_frame,
    heq_of_eq h.originalPacket.backgroundAtlas_frame,
    fun x _ => heq_of_eq (congrFun h.originalPacket.realLift_frame x)⟩

/-- The actual independent jet is supplied by the packet of
this same occurrence, before any new chart is considered. -/
theorem original_jet :
    (∀ᶠ q in atTop, C.reference q ∈ h.original.realDomain) ∧
    ∀ x ∈ h.original.realDomain,
      h.original.realFunction x = (independentJet word K.transfer (A.arguments x) : ℂ) :=
  ⟨h.originalPacket.reference_covered,fun x hx =>
    (h.original.realFunction_identity x hx).symm.trans (h.originalPacket.actual_jet x hx)⟩

#print axioms original_core
#print axioms cut_tails
#print axioms original_uniform
#print axioms original_array
#print axioms original_frame
#print axioms original_jet

end Hilbert16.CleanRoom.PrimitiveTable.Realized
