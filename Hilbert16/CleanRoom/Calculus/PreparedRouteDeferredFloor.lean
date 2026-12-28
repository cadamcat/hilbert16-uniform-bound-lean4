import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteStore
import Hilbert16.CleanRoom.Calculus.PreparedRouteVisible
import Hilbert16.CleanRoom.Calculus.PreparedRouteVisibleRecipe
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The deferred numerical floor of prepared elimination -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

/-- A reference record is already present as a free coordinate or as a
stored ordinary output on the prepared chart. Source: `05-elimination.tex:70–83,935–937`. -/
inductive PreparedRecord (E : PreparedEndpoint later source) where
  | coordinate (i : Fin (E.n + E.k))
  | scalar (i : Fin (E.d + 1))

def PreparedRecord.read {E : PreparedEndpoint later source} (r : PreparedRecord E)
    (x : Space (E.n + E.k)) : ℝ :=
  match r with
  | .coordinate i => x i
  | .scalar i => (E.slots i).value x

/-- The active chart, its sequence of reference records and its original
clock are selected before adjoining a realization of the numerical floor.
Reference records can come from the projected center chart.
Source: `05-elimination.tex:636–647,836–852,1009–1015`. -/
structure PreparedDeferredStart (X : PreparedEndpoint later source) where
  chart : PreparedEndpoint later source
  physical : RealPacketMap (X.slots 0) (chart.slots 0)
  clock : ℕ → ℕ
  strict : StrictMono clock
  root_clock : chart.chain.index = X.chain.index ∘ clock
  root_map : ∀ x ∈ (chart.slots 0).core.realDomain,
    chart.chain.rootMap.map x = X.chain.rootMap.map (physical.map x)
  count : ℕ
  record : Fin count → PreparedRecord chart

/-- The selected active chart is first retested on a matched saturation.
The numerical floor is then stored on that retest. Coordinates added
by the saturation are exogenous and the two power inequalities hold
at the augmented references on the storage clock.
Source: `05-elimination.tex:593–605,838–845,896–898`. -/
structure PreparedFloorRealization {X : PreparedEndpoint later source}
    (B : PreparedDeferredStart X) (δ : NumericalWidth) where
  reference : PreparedEndpoint later source
  retained : PreparedRetention B.chart reference
  referenceClock : ℕ → ℕ
  replayed : retained.Chronological referenceClock
  formula : PacketFormula (reference.d + 1) reference.n reference.m reference.k
  valid : Stage.wellFormed reference.slots reference.anchors formula
  read : (PreparedState.initial (A := reference.anchors) reference.chain.ready.1).Reading
    (value reference.slots formula)
  positiveReading : (read.next.fields read.slot).Positive
  factor : FlagExponent reference.m
  strict_order : 0 < factor
  unit : Option (Fin (reference.d + 1))
  width_read : ∀ x ∈ (read.stored 0).core.realDomain,
    (read.stored (Fin.last (reference.d + 1))).value x = (read.stored 0).monomial factor x *
      (unit.map (fun j => (read.stored j.castSucc).value x)).getD 1
  unit_positive : ∀ x ∈ (read.stored 0).core.realDomain,
    0 < (unit.map (fun j => (read.stored j.castSucc).value x)).getD 1
  unit_limit : ∃ c : ℝ, 0 < c ∧ Tendsto (fun a =>
    (unit.map (fun j => (read.stored j.castSucc).value (read.storedMap.anchors.point a))).getD 1)
      atTop (𝓝 c)
  compare : ∃ N : ℕ, 0 < N ∧ ∀ᶠ a in atTop,
    let r := (read.stored (Fin.last (reference.d + 1))).value (read.storedMap.anchors.point a)
    let d := δ.value (B.clock (referenceClock (read.storedMap.subsequence a)))
    d ^ N ≤ r ∧ r ^ N ≤ d

namespace PreparedFloorRealization

variable {X : PreparedEndpoint later source} {B : PreparedDeferredStart X} {δ : NumericalWidth}
  (R : PreparedFloorRealization B δ)

def chart : PreparedEndpoint later source :=
  (R.reference.chain.absorb R.reference.chain.ready.1 R.formula R.valid R.read R.positiveReading).endpoint

def slot : Fin (R.chart.d + 1) := Fin.last (R.reference.d + 1)

def clock : ℕ → ℕ := R.referenceClock ∘ R.read.storedMap.subsequence

theorem clock_strict : StrictMono R.clock := R.replayed.1.strict.comp R.read.storedMap.strictMono

theorem positive (a : ℕ) : 0 < preparedSamples R.chart R.slot a := by
  change 0 < (R.read.stored (Fin.last (R.reference.d + 1))).value (R.read.storedMap.anchors.point a)
  rw [R.width_read _ (R.read.storedMap.anchors.admissible a)]
  exact mul_pos (Real.exp_pos _) (R.unit_positive _ (R.read.storedMap.anchors.admissible a))

/-- Every fixed numerical floor power can be made smaller than a
prescribed power of the stored realization on its own selected clock.
Source: `05-elimination.tex:593–605,701–705,725–729,873–889`. -/
theorem negligible_on_clock {v : ℕ → ℝ} (small : FloorNegligible δ v) (M : ℕ) :
    ∀ᶠ a in atTop, |v (B.clock (R.clock a))| ≤ preparedSamples R.chart R.slot a ^ M := by
  obtain ⟨N, _, compare⟩ := R.compare
  have along := (B.strict.comp R.clock_strict).tendsto_atTop.eventually (small (N * M))
  filter_upwards [along, compare] with a hv hr
  have lower : δ.value (B.clock (R.clock a)) ^ N ≤ preparedSamples R.chart R.slot a := hr.1
  change ‖v (B.clock (R.clock a))‖ ≤ δ.value (B.clock (R.clock a)) ^ (N * M) at hv
  rw [Real.norm_eq_abs, pow_mul] at hv
  exact hv.trans (pow_le_pow_left₀ (pow_nonneg (δ.positive _).le _) lower M)

end PreparedFloorRealization

/-- The numerical powers for the actual maps and record outputs are
chosen before record accuracy. Source: `05-elimination.tex:649–655,891–909,931–941`. -/
structure PreparedDeferredPowers where
  sourceRadius : ℕ
  imageRadius : ℕ
  forward : ℕ → ℕ
  inverse : ℕ
  records : ℕ → ℕ
  divisors : ℕ

/-- Coordinate replacements in a prepared history, excluding formula
stores and recuts. Source: `05-elimination.tex:660–668,970–982`. -/
inductive PreparedReplacement where
  | affine (n : ℕ)
  | passive (q : ℕ)
  | restrict (n : ℕ)
  | solve (n q : ℕ)

private def replacement : Instruction → Option PreparedReplacement
  | .affine (n := n) .. => some (.affine n)
  | .passive (q := q) .. => some (.passive q)
  | .restrict n => some (.restrict n)
  | .solve (n := n) (q := q) .. => some (.solve n q)
  | _ => none

/-- A signed zero coefficient on its own ordinary inputs. -/
structure PreparedPrefixGerm where
  n : ℕ
  base : Space n
  coefficient : Bool → ComplexOrdinaryGerm base

/-- A prefix specifies limiting equation and analytic argument germs on
its actual independent ordinary inputs. The finite monomial generator
list and powers precede the requested accuracy. Source: `05-elimination.tex:403–435,660–673,970–982`. -/
structure PreparedDeferredPrefix (M : ℕ) where
  replacements : List PreparedReplacement
  equations : List PreparedPrefixGerm
  arguments : List AnalyticProfile
  divisors : List (FlagExponent M)
  powers : PreparedDeferredPowers

open Classical in
private def storedFormula {N : ℕ} (p : PreparedPosition later source N) :
    Option (PacketFormula (p.before.d + 1) p.before.n p.before.m p.before.k) :=
  if h : ∃ f : PacketFormula (p.before.d + 1) p.before.n p.before.m p.before.k,
      p.instruction = .absorb f then some h.choose else none

open Classical in
private def equationGerms {N : ℕ} (p : PreparedPosition later source N) : List PreparedPrefixGerm :=
  if h : ∃ (l q : ℕ) (c : Space l) (u : Space q) (idx : Fin q → Fin (p.before.d + 1)),
      p.instruction = .solve c u idx then
    List.ofFn fun i : Fin h.choose_spec.choose =>
      ⟨p.before.n, p.before.b, fun s =>
        ((p.before.slots (h.choose_spec.choose_spec.choose_spec.choose_spec.choose i)).core.tree.array s).coeff 0⟩
  else []

private def preparedArgumentProfile (E : PreparedEndpoint later source)
    (call : AnalyticCall (E.d + 1) E.n E.m E.k) (profile : AnalyticProfile) : Prop :=
  ∃ read : ∀ i, (PreparedState.initial (A := E.anchors) E.chain.ready.1).Reading
    (value E.slots (call.args i)),
    profile = ⟨E.n, E.b, call.arity, fun i s => (((read i).next.fields (read i).slot).core.tree.array s).coeff 0⟩ ∧
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ t ∈ ball E.b r,
      let x : Space (E.n + E.k) := Fin.append t (packetFreeInput (E.anchors.point a))
      (∀ i, x ∈ ((read i).next.fields (read i).slot).core.realDomain) ∧
      (fun i : Fin call.arity => (value E.slots (call.args i) x : ℂ)) ∈ call.room

/-- The accumulated analytic arguments and defining equations are read
from the literal instructions in a prefix. A literal negative exponent
must be generated by the announced list, with multiplicities allowed to
vary after choosing the accuracy. Source: `05-elimination.tex:408–435,660–673`. -/
def PreparedDeferredPrefix.reads {N M : ℕ} (D : PreparedDeferredPrefix M)
    (ops : List (PreparedPosition later source N)) (x : ℕ → Space N) (ρ : ℕ → ℝ) : Prop :=
  ops.filterMap (fun p => replacement p.instruction) = D.replacements ∧
  ops.flatMap equationGerms = D.equations ∧
  (∀ a ∈ D.arguments, ∃ p ∈ ops, ∃ f : PacketFormula (p.before.d + 1) p.before.n p.before.m p.before.k,
    storedFormula p = some f ∧ ∃ c ∈ f.calls, preparedArgumentProfile p.before c a) ∧
  (∀ p ∈ ops, ∀ f : PacketFormula (p.before.d + 1) p.before.n p.before.m p.before.k,
    storedFormula p = some f →
    (∀ c ∈ f.calls, ∃ a ∈ D.arguments, preparedArgumentProfile p.before c a) ∧
    ∃ h : p.before.m = M,
      (∀ e ∈ recipeMonomials f, let v := exponentOfCoordinates p.before.m e
        v < 0 → ∃ w : Fin D.divisors.length → ℕ, -v = ∑ j : Fin D.divisors.length, w j •
          exponentOfCoordinates p.before.m (exponentCoordinates M (D.divisors.get j) ∘ Fin.cast h)) ∧
      (∀ d ∈ D.divisors, ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in atTop, C * ρ a ^ D.powers.divisors ≤
        (p.before.slots 0).monomial
          (exponentOfCoordinates p.before.m (exponentCoordinates M d ∘ Fin.cast h)) (p.input (x a))))

/-- One measured member of the deferred family. The transported floor,
physical map and record variables belong to this same reached chart.
Source: `05-elimination.tex:636–647,878–941,943–968`. -/
structure PreparedDeferredMember {X : PreparedEndpoint later source} (i : Fin (X.d + 1))
    {B : PreparedDeferredStart X} {δ : NumericalWidth} (R : PreparedFloorRealization B δ)
    (M order accuracy : ℕ) (powers : PreparedDeferredPowers) where
  chart : PreparedEndpoint later source
  physical : RealPacketMap (X.slots 0) (chart.slots 0)
  floor : RealPacketMap (R.chart.slots 0) (chart.slots 0)
  clock : ℕ → ℕ
  strict : StrictMono clock
  hit : ∀ a, physical.map (chart.anchors.point a) = X.anchors.point (B.clock (R.clock (clock a)))
  exogenousCount : ℕ
  exogenousInputs : Fin exogenousCount ↪ Fin (R.chart.n + R.chart.k)
  exogenousCoordinates : Fin exogenousCount ↪ Fin (chart.n + chart.k)
  exogenous_new : range exogenousInputs =
    (range (Fin.castAdd R.chart.k ∘ R.retained.ordinary) ∪
      range (Fin.natAdd R.chart.n ∘ R.retained.free))ᶜ
  exogenous_read : ∀ x ∈ (chart.slots 0).core.realDomain, ∀ e,
    floor.map x (exogenousInputs e) = x (exogenousCoordinates e)
  active : Nat.card {j : Fin chart.n // Fin.castAdd chart.k j ∉ range exogenousCoordinates} ≤ X.n
  value : ∀ x ∈ (chart.slots 0).core.realDomain,
    |(X.slots i).value (physical.map x)| ≤ (R.chart.slots R.slot).value (floor.map x) ^ M
  record : Fin B.count → PreparedRecord chart
  estimates : ∃ C c h : ℝ, 0 < C ∧ 0 < c ∧ 0 < h ∧ ∀ᶠ a in atTop,
    let x := chart.anchors.point a
    let r := (R.chart.slots R.slot).value (R.chart.anchors.point (clock a))
    let augmented := fun y => Fin.append (physical.map y) (y ∘ exogenousCoordinates)
    let records := fun y j => (record j).read y
    let U := {y ∈ ball x (c * r ^ powers.sourceRadius) | ∀ j : Fin X.k,
      y (Fin.natAdd chart.n (physical.oldFree j)) = x (Fin.natAdd chart.n (physical.oldFree j))}
    let V := {y ∈ ball (augmented x) (h * r ^ powers.imageRadius) | ∀ j : Fin X.k,
      y (Fin.castAdd exogenousCount (Fin.natAdd X.n j)) =
        augmented x (Fin.castAdd exogenousCount (Fin.natAdd X.n j))}
    U ⊆ (chart.slots 0).core.realDomain ∧
    (∀ y ∈ U, ∀ j, 1 ≤ j → j ≤ max order 2 →
      ‖iteratedFDeriv ℝ j augmented y‖ ≤ C * (r ^ powers.forward j)⁻¹ ∧
      ‖iteratedFDeriv ℝ j records y‖ ≤ C * (r ^ powers.records j)⁻¹) ∧
    ‖records x - (fun j => (B.record j).read (B.chart.anchors.point (R.clock (clock a))))‖ ≤ C * r ^ accuracy ∧
    ∃ inverse : Space ((X.n + X.k) + exogenousCount) → Space (chart.n + chart.k),
      inverse (augmented x) = x ∧ MapsTo inverse V U ∧ RightInvOn inverse augmented V ∧
      ContDiffOn ℝ 1 inverse V ∧
      ∀ y ∈ V, ‖fderiv ℝ inverse y‖ ≤ C * (r ^ powers.inverse)⁻¹ ∧
        ∀ j : Fin exogenousCount,
          ‖fderiv ℝ (records ∘ inverse) y (Pi.single (Fin.natAdd (X.n + X.k) j) 1)‖ ≤ C * r ^ accuracy

/-- The negligible assertion fixes the active data and reference records
before adjoining a floor. A matched floor, tolerance and finite order
fix the quantitative powers and the finite prefix profile before the
record accuracy is requested. Source: `05-elimination.tex:636–673`. -/
def PreparedDeferredAssertion (later : LaterWordsFamily) (source : RootCertificate P A)
    : Prop :=
  PreparedRouteLaws later source →
  ∀ (X : PreparedEndpoint later source) (i : Fin (X.d + 1)) (δ : NumericalWidth),
    FloorNegligible δ (preparedSamples X i) →
    ∃ B : PreparedDeferredStart X, Nonempty (PreparedFloorRealization B δ) ∧
      ∀ (R : PreparedFloorRealization B δ) (M order : ℕ),
        ∃ (powers : PreparedDeferredPowers) (profile : List (PreparedDeferredPrefix R.chart.m)),
          ∀ accuracy : ℕ, ∃ E : PreparedDeferredMember i R M order accuracy powers,
            R.chart.Earlier E.chart ∧
            ∃ (boundary : Fin (profile.length + 1) → ℕ) (_ : StrictMono boundary),
              boundary 0 = R.chart.path.length ∧ boundary (Fin.last profile.length) = E.chart.path.length ∧
              ∀ j : Fin profile.length,
                let ops := (E.chart.path.drop (boundary j.castSucc)).take
                  (boundary j.succ - boundary j.castSucc)
                (profile.get j).reads ops E.chart.anchors.point
                  (fun a => (R.chart.slots R.slot).value (R.chart.anchors.point (E.clock a)))

end Hilbert16.CleanRoom.Route
