import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Realization of a deferred numerical floor

A realization specifies a saturated extension, its reference inputs
and the current monomial. The numerical comparison uses a reference
unit. On that same chart every regular unit of positive limiting
value with moderate divisors can multiply the monomial before the tolerances are chosen.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I V : Endpoint source}

/-- Bounded additions are written first and centered at their
ordinary limits. The last slots remain available for solving the
old regular equations. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:35–48,84–98,593–605`. -/
structure FloorPlan (I : Endpoint source) where
  extension : FlagSaturation (packetOrdinaryFlag I.field.core I.anchors)
  free : Fin I.k ↪o Fin extension.freeCount
  preserves : ∀ i, extension.oldNode (I.F.freeNode i) = extension.signature.freeNode (free i)
  ordinary : extension.OrdinaryAddedBackgrounds
  retained : ∀ i, (extension.retainedOrdinary i).val = (extension.ordinaryCount - I.n) + i.val
  centered : ∀ j, j ∉ range extension.retainedOrdinary → extension.flag.ordinaryLimit j = 0
  exponent : Space extension.scaleCount
  strict : 0 < exponentOfCoordinates extension.scaleCount exponent
  remainder : Option (ℝ × Space extension.ordinaryCount)

namespace FloorPlan

variable (R : FloorPlan I)

/-- Reference width for the numerical test. The additional bounded
coordinate in the promotion of a numerical floor, when needed,
is part of this extension. The continuation below also tests all
other regular units with moderate divisors. Source: `05-elimination.tex:593–605,836–845`. -/
def width : Width (I.d + 1) R.extension.ordinaryCount R.extension.scaleCount
    R.extension.freeCount :=
  ⟨R.exponent, R.strict, match R.remainder with
    | none => .const 1
    | some (c,v) => .logUnit c v⟩

/-- The numerical realization has no named scalar operands. It therefore
has the same formula on a retest with additional named scalars. -/
def widthAt (d : ℕ) : Width (d+1) R.extension.ordinaryCount R.extension.scaleCount
    R.extension.freeCount :=
  ⟨R.exponent,R.strict,match R.remainder with
    | none => .const 1
    | some (c,v) => .logUnit c v⟩

@[simp] theorem widthAt_self : R.widthAt I.d=R.width := rfl

def unit (a : ℕ) : ℝ :=
  match R.remainder with
  | none => 1
  | some (c,v) => Real.exp (-(c + ∑ j, v j * R.extension.flag.ordinary a j))

def value (a : ℕ) : ℝ :=
  R.unit a * Real.exp (-(∑ i, R.exponent i * R.extension.flag.sequence.scale a i))

theorem positive (a : ℕ) : 0 < R.value a := by
  refine mul_pos ?_ (Real.exp_pos _)
  unfold unit
  split
  · exact one_pos
  · exact Real.exp_pos _

/-- Test the numerical floor at the augmented reference input.
Its sequence is read before the choice of chart rooms.
Source: `05-elimination.tex:593–605,636–649,836–845`. -/
def Realizes (B : Segment X I V) (δ : NumericalWidth) : Prop :=
  Tendsto R.value atTop (𝓝 0) ∧
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ a in atTop,
    let M := |Real.log (δ.value (B.clock (R.extension.subsequence a)))|
    c * M ≤ |Real.log (R.value a)| ∧ |Real.log (R.value a)| ≤ K * M

/-- The added dependent rows read on real inputs. After the old ordinary
steps only these values are compared, along every regime of the chart: a
solved coordinate is near its base only there. The formal arrays of the rows are
tested on the primitive chart, by `Refinement.Added`.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:593–605`. -/
def addedRows {U : Type} (K : PacketCore U R.extension.signature R.extension.ordinaryCount
    R.extension.flag.ordinaryLimit) : Prop :=
  let S := R.extension
  ∀ i, i ∉ range S.oldNode → i ∉ range S.signature.freeNode →
    ∃ (g : Space S.ordinaryCount → ℝ) (_ : AnalyticAt ℝ g S.flag.ordinaryLimit)
      (D : Set (Space S.ordinaryCount)), IsOpen D ∧ S.flag.ordinaryLimit ∈ D ∧
      (∀ y ∈ S.flag.chart, packetOrdinaryInput (n := S.ordinaryCount) (k := S.scaleCount) y ∈ D →
        S.flag.backgroundValue i y = g (packetOrdinaryInput y)) ∧
      ∀ W : PacketRegimeWitness K, ∀ᶠ a in atTop,
        K.realBackgroundFunction (W.point a) i = g (packetOrdinaryInput (W.point a))

theorem addedRows_of_added {U : Type} {K : PacketCore U R.extension.signature
    R.extension.ordinaryCount R.extension.flag.ordinaryLimit}
    (h : Refinement.Added R.extension K) : R.addedRows K := by
  intro i fresh dep
  obtain ⟨g,an,D,op,base,flag,real,_⟩ := h i fresh dep
  exact ⟨g,an,D,op,base,flag,fun W => Eventually.of_forall fun a => real _ (W.admissible a)⟩

open Classical in
/-- Use a representative of the same exogenous germ on the chosen
primitive room. Both determinations retain its terminal coefficient.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:1038–1051`. -/
def primitiveRows {U : Type} {N : ℕ} {c : Space N}
    (K : PacketCore U R.extension.signature N c)
    (size : R.extension.ordinaryCount - I.n ≤ N) : Prop :=
  let π := coordinateSelector (𝕜 := ℝ) (Fin.castLE size)
  Rows R.extension fun i f =>
    ∃ (g : Space N → ℝ) (an : AnalyticAt ℝ g c), g =ᶠ[𝓝 c] f ∘ π ∧
      (∀ x ∈ K.realDomain, K.realBackgroundFunction x i = g (packetOrdinaryInput x)) ∧
      ∀ sign ν, ((K.backgroundAtlas i).tree.array sign).coeff ν =
        if ν = 0 then realCoefficientGerm g an else 0

/-- The prescribed numerical row models on the actual primitive
first chart of the retested endpoint. Source:
`04-calculus.tex:1121–1133,05-elimination.tex:593–605,838–845`. -/
def PrimitiveRowsAtStart (J : Endpoint source) : Prop :=
  ∃ (U : Type) (N d : ℕ) (c : Space N)
    (Z : Fin (d+1) → RealPacketField U R.extension.signature N c)
    (D : PacketRegimeWitness (Z 0).core) (H : StageHistory source Z D),
    J.first = H.endpoint ∧
    ∃ size : N-I.first.n = R.extension.ordinaryCount-I.n,
      R.primitiveRows (Z 0).core (size ▸ Nat.sub_le N I.first.n)

/-- Choose a retested chart on the prescribed extension, retaining
the exact old slots, the exogenous reference points and the width.
The unit may be a regular positive expression of the actual
inputs with moderate divisors, including a nonaffine exponential. Its room
and all later bounds can depend on that expression. The strict
monomial fixes the logarithmic comparison class.
Source: `05-elimination.tex:165–173,495–523,593–605,636–673,875–899`,
`04-calculus.tex:1107–1137`. -/
def OnChart (goal : ∀ J : Endpoint source, Retention I J → (ℕ → ℕ) → StageWidth J → Prop) :
    Prop :=
  let S := R.extension
  ∃ (U : Type) (d : ℕ)
    (Y : Fin (d + 1) → RealPacketField U S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (B : PacketRegimeWitness (Y 0).core) (H : StageHistory source Y B),
    let J := H.endpoint
    ∃ (p : Retention I J) (t : ℕ → ℕ),
      StrictMono t ∧ p.node = S.oldNode ∧ p.free = R.free ∧ p.ordinary = S.retainedOrdinary ∧
      (∀ᶠ a in atTop, B.point a = Refinement.point S (t a)) ∧
      (∀ᶠ a in atTop, B.flag.scale a = S.flag.sequence.scale (t a)) ∧
      R.PrimitiveRowsAtStart J ∧ p.LiteralStart (S.subsequence ∘ t) ∧
      (R.widthAt d).Regular J ∧ (∀ᶠ a in atTop, (R.widthAt d).current J (B.point a) = R.value (t a)) ∧
      ∀ w : StageWidth J, w.exponent = R.exponent → w.Regular J → w.moderateUnit J →
        goal J p (S.subsequence ∘ t) w

#print axioms positive
#print axioms primitiveRows
#print axioms OnChart

end FloorPlan
end Hilbert16.CleanRoom
