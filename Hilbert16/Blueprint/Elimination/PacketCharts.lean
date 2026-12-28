import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ChronologicalReplayDomains.RegularReplay.Blocks
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Real packet fields and retained chart maps

Fields retain their actual local realizations and full differentiated packet
data. A selected sequence is separate from that data's regime witness. Chart
maps recover every old free input from an explicit source coordinate.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- A real scalar field with full differentiated packet data. Formal positivity
is an additional hypothesis and does not prescribe the numerical sign.
Source: `05-elimination.tex:43–67,618–626`. -/
structure RealPacketField (Tag : Type) {m k : ℕ} (F : FlagSignature m k)
    (n : ℕ) (b : Space n) where
  core : PacketCore Tag F n b
  data : PacketData core
  path_supply : PacketPathSupply core data
  value : Space (n + k) → ℝ
  analytic : AnalyticOnNhd ℝ value core.realDomain
  actual : ∀ x hx, (core.realCentral x hx).value = (value x : ℂ)

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

def RealPacketField.ordinaryInput (_P : RealPacketField Tag F n b)
    (x : Space (n + k)) : Space n := fun i => x (Fin.castAdd k i)

def RealPacketField.freeInput (_P : RealPacketField Tag F n b)
    (x : Space (n + k)) : Space k := fun i => x (Fin.natAdd n i)

/-- Current scales are exponentials of their selected lifted logarithms. -/
def RealPacketField.scale (P : RealPacketField Tag F n b) (x : Space (n + k))
    (i : Fin m) : ℝ := by
  classical
  exact if hx : x ∈ P.core.realDomain then
    Real.exp (P.core.realLogarithm x hx i).value.re else 1

/-- An exponential monomial is evaluated at current scales, rather than at
their logarithms. Source: `02-flags.tex:73–80`; `03-separation.tex:228–235`. -/
def RealPacketField.monomial (P : RealPacketField Tag F n b)
    (ν : Retest.FlagExponent m) (x : Space (n + k)) : ℝ :=
  Real.exp (-(∑ i, exponentCoordinates m ν i * P.scale x i))

/-- Differentiate the actual field at fixed independent free inputs, before
any graph restriction. Source: `05-elimination.tex:264–281,710–724`. -/
def RealPacketField.ordinaryJet (P : RealPacketField Tag F n b) (order : ℕ)
    (x : Space (n + k)) :=
  iteratedFDeriv ℝ order (fun t => P.value (Fin.append t (P.freeInput x))) (P.ordinaryInput x)

def realCoefficientGerm {n : ℕ} {b : Space n} (f : Space n → ℝ)
    (hf : AnalyticAt ℝ f b) : ComplexOrdinaryGerm b :=
  ComplexOrdinaryGerm.ofFun (fun t => (f t : ℂ))
    (((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).analyticAt _).comp hf)

/-- A regular ordinary limiting germ, with differentiated convergence tested
on arbitrary actual target sequences in a smaller genuine ordinary room.
No convergence of an infinite exponential series is asserted.
Source: `05-elimination.tex:60–67,691–699`. -/
structure OrdinaryPacketLimit (P : RealPacketField Tag F n b) where
  value : Space n → ℝ
  analytic_at : AnalyticAt ℝ value b
  room : ℝ
  room_positive : 0 < room
  analytic : AnalyticOnNhd ℝ value (Metric.ball b room)
  room_inside : Metric.ball b room ⊆ P.core.ordinaryDomain
  zero_coefficient : ∀ sign,
    (P.core.tree.array sign).coeff 0 = realCoefficientGerm value analytic_at
  convergence : ∀ (order : ℕ) (R : PacketRequest m n k b),
    ∃ R' : PacketRequest m n k b, R.Refines R' ∧
      (∀ t : Space n, (fun j => (t j : ℂ)) ∈ R'.ordinary.smaller → t ∈ Metric.ball b room) ∧
      ∀ T : PacketTargets P.core R',
        Tendsto (fun q => P.ordinaryJet order (T.point q) -
          iteratedFDeriv ℝ order value (P.ordinaryInput (T.point q))) atTop (𝓝 0)

/-- A chart map retains a full open source, actual packet pullback, all old
scale nodes, and exact recovery of every old independent free coordinate.
Source: `05-elimination.tex:5–10,84–98,623–626`. -/
structure RealPacketMap (P : RealPacketField Tag F n b)
    {Tag' : Type} {m' k' n' : ℕ} {F' : FlagSignature m' k'} {b' : Space n'}
    (Q : RealPacketField Tag' F' n' b') where
  map : Space (n' + k') → Space (n + k)
  analytic : AnalyticOnNhd ℝ map Q.core.realDomain
  admissible : ∀ x ∈ Q.core.realDomain, map x ∈ P.core.realDomain
  actual_pullback : ∀ x ∈ Q.core.realDomain, Q.value x = P.value (map x)
  oldNode : Fin m ↪o Fin m'
  oldFree : Fin k ↪ Fin k'
  free_node : ∀ j, oldNode (F.freeNode j) = F'.freeNode (oldFree j)
  free_input : ∀ x ∈ Q.core.realDomain, ∀ j,
    map x (Fin.natAdd n j) = x (Fin.natAdd n' (oldFree j))
  current_scale : ∀ x ∈ Q.core.realDomain, ∀ i, Q.scale x (oldNode i) = P.scale (map x) i

/-- A chart through the specified anchor sequence, after an explicit
subsequence. It need not use the PacketData record's own regime witness. -/
structure AnchoredPacketMap (P : RealPacketField Tag F n b)
    (A : PacketRegimeWitness P.core)
    {Tag' : Type} {m' k' n' : ℕ} {F' : FlagSignature m' k'} {b' : Space n'}
    (Q : RealPacketField Tag' F' n' b') extends RealPacketMap P Q where
  anchors : PacketRegimeWitness Q.core
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  exact_hit : ∀ q, map (anchors.point q) = A.point (subsequence q)

/-- Positivity refers to both full ordinary-germ arrays. -/
def RealPacketField.Positive (P : RealPacketField Tag F n b) : Prop :=
  P.core.tree.array.IsPositive

/-- The old free input is an explicit coordinate of every mapped point. -/
theorem RealPacketMap.free_recovery {P : RealPacketField Tag F n b}
    {Tag' : Type} {m' k' n' : ℕ} {F' : FlagSignature m' k'} {b' : Space n'}
    {Q : RealPacketField Tag' F' n' b'} (M : RealPacketMap P Q)
    {x : Space (n' + k')} (hx : x ∈ Q.core.realDomain) :
    P.freeInput (M.map x) = fun j => Q.freeInput x (M.oldFree j) := by
  funext j
  exact M.free_input x hx j

/-- Varying a retained old free input gives a different original tuple.
Source: `05-elimination.tex:1106–1114`. -/
theorem RealPacketMap.map_ne_of_oldFree_ne {P : RealPacketField Tag F n b}
    {Tag' : Type} {m' k' n' : ℕ} {F' : FlagSignature m' k'} {b' : Space n'}
    {Q : RealPacketField Tag' F' n' b'} (M : RealPacketMap P Q)
    {x y : Space (n' + k')} (hx : x ∈ Q.core.realDomain) (hy : y ∈ Q.core.realDomain)
    (j : Fin k) (h : Q.freeInput x (M.oldFree j) ≠ Q.freeInput y (M.oldFree j)) :
    M.map x ≠ M.map y := by
  intro heq
  apply h
  change x (Fin.natAdd n' (M.oldFree j)) = y (Fin.natAdd n' (M.oldFree j))
  have hf := congrArg (fun z => z (Fin.natAdd n j)) heq
  simpa only [M.free_input x hx j, M.free_input y hy j] using hf

/-- The identity chart retains every original free input, current scale
and specified anchor. Source: `05-elimination.tex:5–10,84–98,623–626`. -/
def AnchoredPacketMap.identity {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core) :
    AnchoredPacketMap P A P where
  map := id
  analytic := analyticOnNhd_id
  admissible := fun _ h => h
  actual_pullback := fun _ _ => rfl
  oldNode := (OrderIso.refl _).toOrderEmbedding
  oldFree := Function.Embedding.refl _
  free_node := fun _ => rfl
  free_input := fun _ _ _ => rfl
  current_scale := fun _ _ _ => rfl
  anchors := A
  subsequence := id
  strictMono := strictMono_id
  exact_hit := fun _ => rfl

/-- Compose two retained real packet chart maps. -/
def RealPacketMap.comp {P : RealPacketField Tag F n b}
    {Tag' : Type} {m' k' n' : ℕ} {F' : FlagSignature m' k'} {b' : Space n'}
    {Q : RealPacketField Tag' F' n' b'}
    {Tag'' : Type} {m'' k'' n'' : ℕ} {F'' : FlagSignature m'' k''} {b'' : Space n''}
    {R : RealPacketField Tag'' F'' n'' b''}
    (M₁ : RealPacketMap P Q) (M₂ : RealPacketMap Q R) :
    RealPacketMap P R where
  map x := M₁.map (M₂.map x)
  analytic := M₁.analytic.comp M₂.analytic M₂.admissible
  admissible x hx := M₁.admissible (M₂.map x) (M₂.admissible x hx)
  actual_pullback x hx :=
    (M₂.actual_pullback x hx).trans (M₁.actual_pullback (M₂.map x) (M₂.admissible x hx))
  oldNode := M₁.oldNode.trans M₂.oldNode
  oldFree := M₁.oldFree.trans M₂.oldFree
  free_node j := by
    change M₂.oldNode (M₁.oldNode (F.freeNode j)) = F''.freeNode (M₂.oldFree (M₁.oldFree j))
    rw [M₁.free_node j, M₂.free_node (M₁.oldFree j)]
  free_input x hx j := by
    rw [M₁.free_input (M₂.map x) (M₂.admissible x hx) j, M₂.free_input x hx (M₁.oldFree j)]
    rfl
  current_scale x hx i := by
    change R.scale x (M₂.oldNode (M₁.oldNode i)) = P.scale (M₁.map (M₂.map x)) i
    rw [M₂.current_scale x hx (M₁.oldNode i),
      M₁.current_scale (M₂.map x) (M₂.admissible x hx) i]

/-- Compose two anchored packet chart maps along their subsequences. -/
def AnchoredPacketMap.comp {P : RealPacketField Tag F n b}
    {A : PacketRegimeWitness P.core}
    {Tag' : Type} {m' k' n' : ℕ} {F' : FlagSignature m' k'} {b' : Space n'}
    {Q : RealPacketField Tag' F' n' b'}
    {Tag'' : Type} {m'' k'' n'' : ℕ} {F'' : FlagSignature m'' k''} {b'' : Space n''}
    {R : RealPacketField Tag'' F'' n'' b''}
    (M₁ : AnchoredPacketMap P A Q) (M₂ : AnchoredPacketMap Q M₁.anchors R) :
    AnchoredPacketMap P A R where
  toRealPacketMap := M₁.toRealPacketMap.comp M₂.toRealPacketMap
  anchors := M₂.anchors
  subsequence q := M₁.subsequence (M₂.subsequence q)
  strictMono := M₁.strictMono.comp M₂.strictMono
  exact_hit q := by
    change M₁.map (M₂.map (M₂.anchors.point q)) = A.point (M₁.subsequence (M₂.subsequence q))
    rw [M₂.exact_hit q, M₁.exact_hit (M₂.subsequence q)]

#print axioms RealPacketMap.free_recovery
#print axioms RealPacketMap.map_ne_of_oldFree_ne
#print axioms AnchoredPacketMap.identity
#print axioms RealPacketMap.comp
#print axioms AnchoredPacketMap.comp

end Hilbert16.Blueprint.Elimination

