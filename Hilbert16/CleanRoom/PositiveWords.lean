import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeLaw
import Hilbert16.CleanRoom.DerivativeRule
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.OrdinaryBox
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Unit
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Independent jets of positive operands on their real ordinary rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.LocalElimination
open scoped Topology

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

namespace PacketFormula

/-- Differentiate before making any substitution, in the order
of the given independent coordinate word. -/
def jet (f : PacketFormula d n m k) : List (Fin (n+k)) → PacketFormula d n m k
  | [] => f
  | i :: rest => Fin.addCases (fun j => .deriv j (f.jet rest))
      (fun j => .freeDeriv j (f.jet rest)) i

theorem jet_eval (f : PacketFormula d n m k) (word : List (Fin (n+k)))
    (base : Fin d → Space (n+k) → ℝ) (scale : Space (n+k) → Space m) :
    (f.jet word).eval base scale = ambientJet word (f.eval base scale) := by
  induction word with
  | nil => rfl
  | cons i rest ih =>
    induction i using Fin.addCases <;> simp only [jet,Fin.addCases_left,Fin.addCases_right,eval,
      ih,ambientJet]

end PacketFormula

theorem Calculation.derivative_positive {X₀ : Fin (d + 1) → PacketCore T F n b}
    {A : PacketRegimeWitness (X₀ 0)}
    {X Z : RealPacketField T F n b} {v : Space (n+k) → ℝ} {i : Fin (n+k)}
    (pos : X.Positive) (ok : run X₀ A v (derivativeStep X.core i) = some Z) : Z.Positive := by
  obtain ⟨law,eq⟩ := (run_spec _ _ _ _ ok).1.2.2.2.2
  change Z.core.tree.array.IsPositive
  rw [eq]
  exact (selectedDerivative _ law i).positive pos

namespace StageHistory

variable {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
  (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome)
  (pos : ((H.packet f).get ok).Positive)

/-- The selected word of derivatives is computed on the full retained library. -/
def PositiveJet (_ : ((H.packet f).get ok).Positive) (word : List (Fin (N+K))) : Prop :=
  ∃ good : (H.packet (f.jet word)).isSome, ((H.packet (f.jet word)).get good).Positive

private def JetOn (word : List (Fin (N+K))) (Q : PacketCore Tag G N c) : Prop :=
  ComplexDatumLaw Q ∧ PacketRestriction (Y 0).core Q ∧
  (∀ x ∈ Q.realDomain, Q.realFunction x = (ambientJet word (H.value f) x : ℂ)) ∧
  (((H.packet f).get ok).Positive → Q.tree.array.IsPositive) ∧
  ((∀ sign ν, (((H.packet f).get ok).core.tree.array sign).coeff ν ≠ 0 → 0 < ν) →
    ∀ sign ν, (Q.tree.array sign).coeff ν ≠ 0 → 0 < ν)

/-- Read successive derivative cores and their own calculated laws in word order. -/
private def jetSelection (word : List (Fin (N+K))) :
    {Q : PacketCore Tag G N c // H.JetOn f ok word Q} := by
  induction word with
  | nil =>
    let R := (H.packet f).get ok
    have result := H.packet_result f (Option.some_get ok).symm
    refine ⟨R.core, result.complex, result.1, ?_, id, id⟩
    intro x hx
    rw [← R.core.realFunction_identity x hx, R.actual x hx, result.2.2.1 hx] <;> rfl
  | cons i rest ih =>
    obtain ⟨Q, law, cut, identity, positive, strict⟩ := ih
    let Z := realize Q law (fun x hx => by rw [identity x hx, Complex.ofReal_im])
    have actual : EqOn Z.value (ambientJet rest (H.value f)) Q.realDomain :=
      fun x hx => (congrArg Complex.re (identity x hx)).trans (Complex.ofReal_re _)
    let J := Calculation.selectedDerivative Q law i
    exact ⟨J.core, Calculation.derivative_law Q law i, packetRestriction_comp cut J.restriction,
      Calculation.derivative_real_identity law i actual,
      fun h => J.positive (positive h), fun h => J.strict_positive (strict h)⟩

/-- The selected derivative field has the datum and path supply of its computed core. -/
def jetField : List (Fin (N+K)) → RealPacketField Tag G N c
  | [] => (H.packet f).get ok
  | i :: rest =>
    let selected := H.jetSelection f ok (i :: rest)
    realize selected.1 selected.2.1 (fun x hx => by rw [selected.2.2.2.1 x hx, Complex.ofReal_im])

include ok pos in
/-- Independent jets used as real estimates use the selected derivative's own datum.
Source: `04-calculus.tex:197–205,356–402,561–605`. -/
theorem positive_jet_field (word : List (Fin (N+K))) :
    let U := H.jetField f ok word
    ComplexDatumLaw U.core ∧ U.Positive ∧
      PacketRestriction (Y 0).core U.core ∧ EqOn U.value (ambientJet word (H.value f)) U.core.realDomain ∧
      ((∀ sign ν, (((H.packet f).get ok).core.tree.array sign).coeff ν ≠ 0 → 0 < ν) →
        ∀ sign ν, (U.core.tree.array sign).coeff ν ≠ 0 → 0 < ν) := by
  cases word with
  | nil =>
    have result := H.packet_result f (Option.some_get ok).symm
    exact ⟨result.complex, pos, result.1, result.2.2.1, id⟩
  | cons i rest =>
    have rule := (H.jetSelection f ok (i :: rest)).2
    exact ⟨rule.1, rule.2.2.2.1 pos, rule.2.1,
      fun x hx => (congrArg Complex.re (rule.2.2.1 x hx)).trans (Complex.ofReal_re _), rule.2.2.2.2⟩

include ok pos in
/-- Each fixed independent word has an ordinary-ball bound on
the given free tail. Higher orders can use a smaller ball and
a later start. Source: `04-calculus.tex:197–205,356–402,561–605`,
`05-elimination.tex:264–281,452–474`. -/
theorem jet_bounded (word : List (Fin (N+K))) :
    PacketFormula.BoundedNear B.point c (ambientJet word (H.value f)) := by
  let Q := H.jetField f ok word
  obtain ⟨law, positive, cut, value, _⟩ := H.positive_jet_field f ok pos word
  obtain ⟨lim⟩ := limit_of_positive Q law positive
  let z := Germ.value ((Q.core.tree.array true).coeff 0 : Germ (𝓝 c) ℂ)
  have pay (W : PacketRegimeWitness (Y 0).core) :
      ∀ᶠ j in atTop, |ambientJet word (H.value f) (W.point j)| ≤ ‖z‖ + 1 := by
    have conv := limit_at_anchors (P := Y 0) (A := W) cut lim true
    filter_upwards [packetRestriction_eventually_mem_regime cut W
      (PacketRequest.nonempty M N K c).some,
      conv.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))] with j hj hq
    rw [← value hj,← Real.norm_eq_abs,← Complex.norm_real]
    exact le_of_lt hq
  obtain ⟨r,hr,all⟩ := ordinary_box B
    (fun x => |ambientJet word (H.value f) x| ≤ ‖z‖ + 1) pay
  exact ⟨r,‖z‖ + 1,hr,by positivity,all⟩

#print axioms positive_jet_field
#print axioms jet_bounded

end StageHistory
end Hilbert16.CleanRoom
