import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-
Zero subtrees: per-exponent terminal-isolation source record and constructor.

Mathematical names only. At terminal depth the source chooses a new
exponent a above the requested order with its remainder budget
(Source: 03-separation.tex:1226-1238). The record below pins exactly the
per-a inputs the final finite transition needs: the last free coordinate,
a narrowing, the normalized multiplier with its holomorphy, the left
placement with ray coverage, the ordinary coefficient rooms, the
propagation bounds, and the normalized source family. The constructor
assembles the unfrozen terminal-isolation type from these inputs; the
request extension, path identity, anchors, lifts, joins and preserved
values are reflexive, and the two-sided overlap follows from the
quantitative control. Source: 03-separation.tex:435-500,1065-1147,1226-1238.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Every request extends itself. -/
theorem laterRequestExtension_refl {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) : LaterRequestExtension R R := by
  refine ⟨⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, fun _ h => h,
    le_rfl, fun _ => le_rfl, fun t h => h, Finset.Subset.rfl, le_rfl,
    le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩, fun _ _ => le_rfl,
    fun _ h => h, le_rfl, le_rfl, ?_, fun _ ht _ => ht⟩
  intro r h1 h2
  exact (h2 h1).elim

#print axioms laterRequestExtension_refl

/-- Every test shares its path with itself. -/
theorem samePacketPath_refl {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) :
    SamePacketPath T T :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms samePacketPath_refl

/-- The normalized two-sided values agree from the control overlap. -/
theorem terminalOverlap_of_control {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (Q : CoupledQuantitativeControl G) (i : ι)
    (N : AngularNarrowing (A.test i).geometry p)
    (normalizer : ℂ → ℂ) (value : Bool → ℂ → ℂ)
    (hvalue : ∀ sign z, value sign z =
      (G.packet i sign).value z * normalizer z) :
    Set.EqOn (value true) (value false)
      (terminalCoupledDomain N.geometry true p ∩
        terminalCoupledDomain N.geometry false p) := by
  intro z hz
  obtain ⟨hzT, hzF⟩ := hz
  have hcT : z ∈ coupledDomain (A.test i).geometry true p :=
    N.coupled_subset true hzT.1
  have hcF : z ∈ coupledDomain (A.test i).geometry false p :=
    N.coupled_subset false hzF.1
  have hval : (G.packet i true).value z = (G.packet i false).value z :=
    Q.value_overlap i ⟨hcT, hcF⟩
  rw [hvalue true z, hvalue false z, hval]

#print axioms terminalOverlap_of_control

/-- Per-exponent source inputs for the final finite transition.
Source: 03-separation.tex:435-500,1065-1147,1226-1238. -/
structure TerminalIsolationSource {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (last : p.val + 1 = m)
    (earlier : EarlierTerminalZero G a) where
  lastFree : Fin k
  last_free : F.freeNode lastFree = p
  narrowing : AngularNarrowing G.test.geometry p
  domain_open : ∀ sign, IsOpen (terminalCoupledDomain narrowing.geometry sign p)
  normalizer : ℂ → ℂ
  normalizer_formula : ∀ z, normalizer z =
    Complex.exp ((a : ℂ) * Complex.exp (G.test.path.freeLog z lastFree))
  normalizer_holomorphic : AnalyticOnNhd ℂ normalizer G.test.path.domain
  value : Bool → ℂ → ℂ
  value_formula : ∀ sign z, value sign z =
    (G.coupled.packet () sign).value z * normalizer z
  smooth : ∀ sign, ContDiffOn ℝ 1 (value sign)
    (terminalCoupledDomain narrowing.geometry sign p)
  left : ℝ
  left_after_start : G.test.path.start < left
  ready_forward : ∀ u, left ≤ u → G.control.far.threshold.Ready G.test.path u
  ray_covered : ∀ sign (u : ℝ), left < u →
    (u : ℂ) ∈ terminalCoupledDomain narrowing.geometry sign p
  boundary_covered : ∀ sign u, left < u →
    atHeight sign u ((narrowing.geometry.room sign p).good u) ∈
      closure (terminalCoupledDomain narrowing.geometry sign p)
  coefficient_room : ∀ sign,
    G.request.ordinary.larger ⊆ (C.coefficient sign (Function.update ell p a)).domain
  earlier_room : ∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t,
    t ∈ G.request.ordinary.larger →
    (C.coefficient sign (Function.update ell p c)).value t = 0
  constant : ℝ
  constant_positive : 0 < constant
  precision : ℝ
  precision_positive : 0 < precision
  bounded : ∀ sign z, z ∈ terminalCoupledDomain narrowing.geometry sign p →
    left < z.re → ‖value sign z‖ ≤ constant
  evaluation : ∀ sign, FormulaEvaluation (G.evaluation ())
    (childIsolationFormula C sign p ell a) (narrowing.geometry.room sign p).collar
  isolation : ∀ sign word, word ∈ G.request.derivatives → ∀ z,
    z ∈ (narrowing.geometry.room sign p).collar → left < z.re →
      ‖(evaluation sign).jet word z‖ ≤
        constant * Real.exp (-precision * G.test.path.joinCost p z.re)
  boundary_error : ∀ sign u, left < u →
    ‖value sign (atHeight sign u ((narrowing.geometry.room sign p).good u)) -
      (C.coefficient sign (Function.update ell p a)).value
        (G.test.ordinary.value
          (atHeight sign u ((narrowing.geometry.room sign p).good u)))‖ ≤
      constant * Real.exp (-precision * G.test.path.joinCost p u)
  source : ∀ sign q, PacketSource (G.evaluation ()) sign
    ((G.coupled.packet () sign).sourceBand q) G.control.far.threshold
  source_value : ∀ sign q z, (source sign q).value z =
    ((G.coupled.packet () sign).source q).value z * normalizer z
  source_mechanism : ∀ sign q,
    (source sign q).mechanism = ((G.coupled.packet () sign).source q).mechanism
  source_cost : ∀ sign q, (source sign q).cost = ((G.coupled.packet () sign).source q).cost
  source_precision : ∀ sign q, precision ≤ (source sign q).precision
  source_prefactor : ∀ sign q, (source sign q).prefactor ≤ constant
  exact_defect : ∀ sign z, z ∈ terminalCoupledDomain narrowing.geometry sign p →
    left < z.re →
    fderiv ℝ (value sign) z Complex.I - Complex.I * fderiv ℝ (value sign) z 1 =
      ∑ q, (source sign q).value z

/-- The terminal-isolation type from its per-exponent source inputs. -/
noncomputable def terminalIsolation_of_source {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {a : ℝ} {last : p.val + 1 = m}
    {earlier : EarlierTerminalZero G a}
    (src : TerminalIsolationSource G a last earlier) :
    TerminalIsolation G a last earlier where
  next := G
  extension := laterRequestExtension_refl _
  same_path := samePacketPath_refl _
  anchor := le_rfl
  lifts := rfl
  joins := fun _ _ _ => ⟨rfl, fun _ _ _ => rfl⟩
  lastFree := src.lastFree
  last_free := src.last_free
  narrowing := src.narrowing
  domain_open := src.domain_open
  normalizer := src.normalizer
  normalizer_formula := src.normalizer_formula
  normalizer_holomorphic := src.normalizer_holomorphic
  value := src.value
  value_formula := src.value_formula
  smooth := src.smooth
  overlap := terminalOverlap_of_control G.control () src.narrowing
    src.normalizer src.value src.value_formula
  far := G.control.far
  left := src.left
  left_after_start := src.left_after_start
  ready_forward := src.ready_forward
  value_preserved := fun _ _ _ _ => rfl
  ray_covered := src.ray_covered
  boundary_covered := src.boundary_covered
  coefficient_room := src.coefficient_room
  earlier_room := src.earlier_room
  constant := src.constant
  constant_positive := src.constant_positive
  precision := src.precision
  precision_positive := src.precision_positive
  bounded := src.bounded
  evaluation := src.evaluation
  isolation := src.isolation
  boundary_error := src.boundary_error
  source := src.source
  source_value := src.source_value
  source_mechanism := src.source_mechanism
  source_cost := src.source_cost
  source_precision := src.source_precision
  source_prefactor := src.source_prefactor
  exact_defect := src.exact_defect

#print axioms terminalIsolation_of_source

/-- Earlier terminal zeros from the coupled subtree zero. -/
theorem earlierTerminalZero_of_subtreeZero {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ)
    (zero : CoupledSubtreeZero C p ell) :
    EarlierTerminalZero G a := by
  intro c _ sign
  apply zero sign
  intro i
  rw [exponentCoordinates_ofCoordinates]
  show (Function.update ell p c) ⟨i.val, lt_trans i.isLt p.isLt⟩
    = prefixCoefficients ell p i
  have hne : (⟨i.val, lt_trans i.isLt p.isLt⟩ : Fin m) ≠ p := by
    intro heq
    have hv : i.val = p.val := congrArg Fin.val heq
    have hlt : i.val < p.val := i.isLt
    omega
  rw [Function.update_of_ne hne]
  rfl

#print axioms earlierTerminalZero_of_subtreeZero

/-- Per-order terminal exponents with earlier zeros from the top zero.

Source: 03-separation.tex:1226-1238 (a new exponent `a > N` per requested
order; the whole-prefix zero subtree covers every earlier child). -/
theorem terminalEarlierZero_package {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell)
    (zero : CoupledSubtreeZero C p ell) (N : ℝ) :
    ∃ a : ℝ, N ≤ a ∧ EarlierTerminalZero G a :=
  ⟨N + 1, le_add_of_nonneg_right zero_le_one,
    earlierTerminalZero_of_subtreeZero G _ zero⟩

#print axioms terminalEarlierZero_package

/-- The terminal level is always a free node: a non-free node would need a
strictly later node with nonzero coefficient, impossible at the maximum.
Source: 02-flags.tex:33–49. -/
theorem terminalLevel_free {m k : ℕ} (F : FlagSignature m k)
    (p : Fin m) (last : p.val + 1 = m) :
    ∃ lf : Fin k, F.freeNode lf = p := by
  by_contra hcon
  have hmem : p ∉ Set.range F.freeNode := fun ⟨lf, hlf⟩ => hcon ⟨lf, hlf⟩
  obtain ⟨j, hlt, _, _⟩ := F.leading p hmem
  have hj := j.isLt
  rw [Fin.lt_def] at hlt
  omega

#print axioms terminalLevel_free

/-- Inhabitation of the terminal-isolation type on actual data
(with its ray-forced nonempty carrier). -/
def terminalIsolationWitnessStatement : Prop :=
  ∃ (Tag : Type) (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (C : PacketCore Tag F n b) (D : PacketData C) (V : PacketPathSupply C D)
    (p : Fin m) (ell : Space m) (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (last : p.val + 1 = m) (earlier : EarlierTerminalZero G a),
    Nonempty (TerminalIsolation G a last earlier)

end Hilbert16.ZeroTargets
