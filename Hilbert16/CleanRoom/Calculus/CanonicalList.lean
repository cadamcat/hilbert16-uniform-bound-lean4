import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalLeaves
import Hilbert16.CleanRoom.Calculus.ListedLawRules
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.FramePolynomial.Atom
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The canonical list of a presentation

A presentation of a scalar (`RootExpression`) is formed member by member on one frame by the rules of the law of a list
(`04-calculus.tex:185–241,245–354`; `11-counting.tex:838–894`). A list with the law of a list over the frame of a field
extends to a list with the law of a list which keeps the old members and has a member realizing a given expression
(`CanonicalList.extend`): an ordinary coordinate by the coordinate rule, a monomial by the monomial rule on the frame, a
polynomial by the polynomial rule on the members realizing its operands, formed one after the other
(`CanonicalList.extend_family`). The primitive packets and the analytic functions of the ordinary coordinates are
appended by two named rules (`CanonicalList.PrimitiveLeaf`, `CanonicalList.AnalyticLeaf`), and the polynomial rule reads
the joint law of the list (`CanonicalList.JointOfListed`).

The new member realizes the expression on the very cores of the list (`Joint.RealizesAt`), its real function is the
value of the expression on its real room, and its real room holds the real room of the frame
(`CanonicalList.Canonical`). The value of a polynomial is read from a given realization whose real room holds the room
of the frame (`CanonicalList.Certified`): there the value of the polynomial of the operands is the value of the
expression.
Source: `04-calculus.tex:95–109,185–241,245–354,1107–1144`; `11-counting.tex:838–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CanonicalList

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.PacketCalculus Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.Joint Hilbert16.CleanRoom.JointGrowth
open Filter
open scoped Topology

variable {Tag Tag₀ : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

variable (Tag₀) (K : PacketCore Tag F n b)

/-- A core realizes an expression on a frame: on the cores of its own occurrences, with the value of the expression as
real function, on a real room which holds the real room of the frame. -/
def Canonical (f : RootExpression C) (Q : PacketCore Tag F n b) : Prop :=
  ∃ w : Occurrences Tag f, RealizesAt f w Q ∧ (∀ x ∈ Q.realDomain, Q.realFunction x = (f.eval x : ℂ)) ∧
    K.realDomain ⊆ Q.realDomain

/-- An expression has a realization whose real room holds the real room of the frame, with the value of the expression
as real function. -/
def Certified (f : RootExpression C) : Prop :=
  ∃ (w : Occurrences Tag₀ f) (Q : PacketCore Tag₀ F n b), RealizesAt f w Q ∧ K.realDomain ⊆ Q.realDomain ∧
    ∀ x ∈ Q.realDomain, Q.realFunction x = (f.eval x : ℂ)

/-- The polynomial rule reads the joint law of a list with the law of a list over the frame. -/
def JointOfListed : Prop :=
  ∀ {t : ℕ} (Y : Fin t → FrameAtom K), ListedLaw K Y → JointLaw K Y

/-- The primitive rule: a list with the law of a list over the frame passes to the list with a member appended which
realizes a primitive occurrence of a certified presentation. -/
def PrimitiveLeaf : Prop :=
  ∀ {a : ℕ} {κ : ScalarKernel a} (model : PrimitiveCertificate κ) (input : PrimitiveFlagMap model C)
    (word : List (Fin a)), Certified Tag₀ K (.primitive model input word) →
    ∀ {t : ℕ} (Y : Fin t → FrameAtom K), ListedLaw K Y →
      ∃ Z : FrameAtom K, ListedLaw K (Fin.snoc (α := fun _ => FrameAtom K) Y Z) ∧
        Canonical K (.primitive model input word) Z.core

/-- The analytic rule on the ordinary coordinates: a list with the law of a list over the frame passes to the list with
a member appended which realizes an analytic function of the ordinary coordinates. -/
def AnalyticLeaf : Prop :=
  ∀ (g : Space n → ℝ) (G : ComplexSpace n → ℂ) (U : Set (ComplexSpace n)) (real : AnalyticAt ℝ g b) (op : IsOpen U)
    (base : (fun i => (b i : ℂ)) ∈ U) (hol : AnalyticOnNhd ℂ G U)
    (germ : ∀ᶠ t in 𝓝 b, G (fun i => (t i : ℂ)) = (g t : ℂ)),
    Certified Tag₀ K (.analytic g G U real op base hol germ : RootExpression C) →
    ∀ {t : ℕ} (Y : Fin t → FrameAtom K), ListedLaw K Y →
      ∃ Z : FrameAtom K, ListedLaw K (Fin.snoc (α := fun _ => FrameAtom K) Y Z) ∧
        Canonical K (.analytic g G U real op base hol germ : RootExpression C) Z.core

variable {K} in
/-- The extended list keeps the old members. -/
def Extends {t t' : ℕ} (Y : Fin t → FrameAtom K) (Y' : Fin t' → FrameAtom K) : Prop :=
  ∃ keep : Fin t → Fin t', ∀ e, Y' (keep e) = Y e

variable (P : RealPacketField Tag F n b)

/-- The statement of the extension for one expression. -/
def Extension (f : RootExpression C) : Prop :=
  Certified Tag₀ P.core f → ∀ {t : ℕ} (Y : Fin t → FrameAtom P.core), ListedLaw P.core Y →
    ∀ context : Fin t, (Y context).core = P.core →
      ∃ (t' : ℕ) (Y' : Fin t' → FrameAtom P.core) (out : Fin t'),
        Extends Y Y' ∧ ListedLaw P.core Y' ∧ Canonical P.core f (Y' out).core

variable {Tag₀ K P}

theorem Extends.refl {t : ℕ} (Y : Fin t → FrameAtom K) : Extends Y Y :=
  ⟨id, fun _ => rfl⟩

theorem Extends.trans {t t' t'' : ℕ} {Y : Fin t → FrameAtom K} {Y' : Fin t' → FrameAtom K}
    {Y'' : Fin t'' → FrameAtom K} (h : Extends Y Y') (h' : Extends Y' Y'') : Extends Y Y'' := by
  obtain ⟨keep, same⟩ := h
  obtain ⟨keep', same'⟩ := h'
  exact ⟨keep' ∘ keep, fun e => (same' (keep e)).trans (same e)⟩

theorem Extends.snoc {t : ℕ} (Y : Fin t → FrameAtom K) (Z : FrameAtom K) :
    Extends Y (Fin.snoc (α := fun _ => FrameAtom K) Y Z) :=
  ⟨Fin.castSucc, fun e => Fin.snoc_castSucc (α := fun _ => FrameAtom K) Z Y e⟩

/-- The members of a list with a joint law, as a tuple of packets over the frame. -/
def jointOperands {t s : ℕ} {K : PacketCore Tag F n b} {Y : Fin t → FrameAtom K} (J : JointLaw K Y)
    (input : Fin s → Fin t) : PacketTuple K s where
  core i := (Y (input i)).core
  data i := J.choose (input i)
  path_supply i := (J.choose (input i)).pathSupply
  backgroundAtlas i := (Y (input i)).backgroundAtlas_frame
  background i := (Y (input i)).background_frame
  logarithm i := (Y (input i)).logarithm_frame
  lift i := (Y (input i)).realLift_frame
  free_domain i := (Y (input i)).freeDomain_frame

/-- A list with the law of a list extends to one with members realizing every expression of a finite family. -/
theorem extend_family {s : ℕ} (fs : Fin s → RootExpression C) (ih : ∀ i, Extension Tag₀ P (fs i))
    (certs : ∀ i, Certified Tag₀ P.core (fs i)) {t : ℕ} (Y : Fin t → FrameAtom P.core) (law : ListedLaw P.core Y)
    (context : Fin t) (isContext : (Y context).core = P.core) :
    ∃ (t' : ℕ) (Y' : Fin t' → FrameAtom P.core) (outs : Fin s → Fin t'),
      Extends Y Y' ∧ ListedLaw P.core Y' ∧ ∀ i, Canonical P.core (fs i) (Y' (outs i)).core := by
  induction s generalizing t with
  | zero => exact ⟨t, Y, Fin.elim0, Extends.refl Y, law, fun i => i.elim0⟩
  | succ s hs =>
    obtain ⟨t₁, Y₁, outs₁, ⟨keep₁, same₁⟩, law₁, canon₁⟩ :=
      hs (fun i => fs i.castSucc) (fun i => ih i.castSucc) (fun i => certs i.castSucc) Y law context isContext
    obtain ⟨t₂, Y₂, out, ⟨keep₂, same₂⟩, law₂, canon₂⟩ := ih (Fin.last s) (certs (Fin.last s)) Y₁ law₁
      (keep₁ context) ((congrArg FrameAtom.core (same₁ context)).trans isContext)
    refine ⟨t₂, Y₂, Fin.snoc (α := fun _ => Fin t₂) (fun i => keep₂ (outs₁ i)) out,
      ⟨keep₂ ∘ keep₁, fun e => (same₂ (keep₁ e)).trans (same₁ e)⟩, law₂, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using canon₂
    | cast i =>
      simp only [Fin.snoc_castSucc]
      rw [same₂ (outs₁ i)]
      exact canon₁ i

/-- The member realizing a polynomial: the polynomial rule on the members realizing its operands. -/
theorem extension_polynomial (joint : JointOfListed P.core) {s : ℕ} (p : PacketPolynomial s)
    (fs : Fin s → RootExpression C) (ih : ∀ i, Extension Tag₀ P (fs i)) :
    Extension Tag₀ P (.polynomial p fs) := by
  intro cert t Y law context isContext
  obtain ⟨wc, Qc, realizes, room, value⟩ := cert
  have certs (i : Fin s) : Certified Tag₀ P.core (fs i) :=
    ⟨wc.2 i, wc.1 i, (realizes.2 i).1, room.trans (realizes.1.1 i), (realizes.2 i).2⟩
  obtain ⟨t₁, Y₁, outs, ext₁, law₁, canon⟩ := extend_family fs ih certs Y law context isContext
  obtain ⟨keep₁, same₁⟩ := ext₁
  have isContext₁ : (Y₁ (keep₁ context)).core = P.core :=
    (congrArg FrameAtom.core (same₁ context)).trans isContext
  let args := jointOperands (joint Y₁ law₁) outs
  let out := framePolyAtom args p
  have law₂ := law₁.polynomial args p (keep₁ context) isContext₁ outs (fun _ => rfl)
  refine ⟨t₁ + 1, _, Fin.last t₁, Extends.trans ⟨keep₁, same₁⟩ (Extends.snoc Y₁ out), law₂, ?_⟩
  rw [Fin.snoc_last (α := fun _ => FrameAtom P.core)]
  unfold Canonical at canon
  choose ws realizesArgs valueArgs roomArgs using canon
  have jointOut : RootExpression.joint p args.core out.core := polynomial_joint args p
  refine ⟨(args.core, ws), ⟨jointOut, fun i => ⟨realizesArgs i, valueArgs i⟩⟩, fun x hx => ?_, fun x hx => ?_⟩
  · have inFrame : x ∈ P.core.realDomain := polyRealDomain_subset args hx
    have inQ : x ∈ Qc.realDomain := room inFrame
    rw [jointOut.2.2.1 x hx, ← value x inQ, realizes.1.2.2.1 x inQ]
    exact congrArg p.eval (funext fun i =>
      (valueArgs i x (jointOut.1 i hx)).trans ((realizes.2 i).2 x (realizes.1.1 i inQ)).symm)
  · exact (show x ∈ polyRealDomain args from ⟨hx, mem_iInter.mpr fun i => roomArgs i hx⟩)

/-- The member realizing an ordinary coordinate: the coordinate rule on the frame. -/
theorem extension_coordinate (j : Fin n) : Extension Tag₀ P (.coordinate j : RootExpression C) := by
  intro _ t Y law _ _
  refine ⟨t + 1, _, Fin.last t, Extends.snoc Y (coordinateAtom P j), law.coordinate P j, ?_⟩
  rw [Fin.snoc_last (α := fun _ => FrameAtom P.core)]
  exact ⟨ULift.up (), coordinateCore_built C P j, fun _ _ => rfl, subset_rfl⟩

/-- The member realizing a monomial: the monomial rule on the frame, whose scales are those of the chart. -/
theorem extension_monomial (scales : ∀ x ∈ P.core.realDomain, P.scale x = C.scale x) (γ : Space m) :
    Extension Tag₀ P (.monomial γ : RootExpression C) := by
  intro _ t Y law context isContext
  refine ⟨t + 1, _, Fin.last t, Extends.snoc Y (monomialAtom (Y context) γ), law.monomial context γ, ?_⟩
  rw [Fin.snoc_last (α := fun _ => FrameAtom P.core)]
  have core : (monomialAtom (Y context) γ).core = Calculation.currentCore P.core γ :=
    congrArg (fun K => Calculation.currentCore K γ) isContext
  refine ⟨ULift.up (), monomialAtom_built C (Y context) γ, ?_, ?_⟩
  · rw [core]
    intro x hx
    have inFrame : x ∈ P.core.realDomain := (Calculation.current_core_spec P.core γ).2.real_subset hx
    rw [Calculation.current_core_value P γ x hx, scales x inFrame]
    rfl
  · rw [core]
    exact subset_rfl

/-- The member realizing a primitive occurrence: the primitive rule. -/
theorem extension_primitive (prim : PrimitiveLeaf (C := C) Tag₀ P.core) {a : ℕ} {κ : ScalarKernel a}
    (model : PrimitiveCertificate κ) (input : PrimitiveFlagMap model C) (word : List (Fin a)) :
    Extension Tag₀ P (.primitive model input word) := by
  intro cert t Y law _ _
  obtain ⟨Z, law', canon⟩ := prim model input word cert Y law
  refine ⟨t + 1, _, Fin.last t, Extends.snoc Y Z, law', ?_⟩
  rw [Fin.snoc_last (α := fun _ => FrameAtom P.core)]
  exact canon

/-- The member realizing an analytic function of the ordinary coordinates: the analytic rule. -/
theorem extension_analytic (analytic : AnalyticLeaf (C := C) Tag₀ P.core) (g : Space n → ℝ) (G : ComplexSpace n → ℂ)
    (U : Set (ComplexSpace n)) (real : AnalyticAt ℝ g b) (op : IsOpen U) (base : (fun i => (b i : ℂ)) ∈ U)
    (hol : AnalyticOnNhd ℂ G U) (germ : ∀ᶠ t in 𝓝 b, G (fun i => (t i : ℂ)) = (g t : ℂ)) :
    Extension Tag₀ P (.analytic g G U real op base hol germ : RootExpression C) := by
  intro cert t Y law _ _
  obtain ⟨Z, law', canon⟩ := analytic g G U real op base hol germ cert Y law
  refine ⟨t + 1, _, Fin.last t, Extends.snoc Y Z, law', ?_⟩
  rw [Fin.snoc_last (α := fun _ => FrameAtom P.core)]
  exact canon

/-- A list with the law of a list over the frame of a field whose scales are those of the chart extends, keeping its
members, to a list with the law of a list with a member realizing a certified expression. -/
theorem extend (joint : JointOfListed P.core) (prim : PrimitiveLeaf (C := C) Tag₀ P.core)
    (analytic : AnalyticLeaf (C := C) Tag₀ P.core) (scales : ∀ x ∈ P.core.realDomain, P.scale x = C.scale x)
    (f : RootExpression C) : Extension Tag₀ P f := by
  induction f with
  | primitive model input word => exact extension_primitive prim model input word
  | coordinate j => exact extension_coordinate j
  | analytic g G U real op base hol germ => exact extension_analytic analytic g G U real op base hol germ
  | monomial γ => exact extension_monomial scales γ
  | polynomial p fs ih => exact extension_polynomial joint p fs ih

#print axioms extend_family
#print axioms extension_polynomial
#print axioms extension_coordinate
#print axioms extension_monomial
#print axioms extend

end Hilbert16.CleanRoom.CanonicalList
