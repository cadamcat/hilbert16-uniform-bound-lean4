import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.PacketCalculus.TailWindow
/-!
# Evaluation of product tails

Source: 04-calculus.tex:93–109,245–268.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Classical

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Transport of a lifted evaluation along an equality of the raw function. -/
private lemma liftedEvaluation_cast_fn_jet
    {d : ℕ} {g₁ g₂ : LiftedFunction Tag d} (h : g₁ = g₂)
    {Dd : Set ℂ} {input : ℂ → ComplexSpace d}
    (Ev : LiftedEvaluation g₁ Dd input) : (h ▸ Ev).jet = Ev.jet := by
  subst h
  rfl

private lemma liftedEvaluation_cast_fn_lift
    {d : ℕ} {g₁ g₂ : LiftedFunction Tag d} (h : g₁ = g₂)
    {Dd : Set ℂ} {input : ℂ → ComplexSpace d}
    (Ev : LiftedEvaluation g₁ Dd input) : (h ▸ Ev).lift = Ev.lift := by
  subst h
  rfl

/-- Restrict an evaluation to a smaller domain (reps and jets unchanged). -/
private def liftedEvaluation_restrict {d : ℕ} {g : LiftedFunction Tag d}
    {D D' : Set ℂ} {input : ℂ → ComplexSpace d}
    (Ev : LiftedEvaluation g D input) (hsub : D' ⊆ D) :
    LiftedEvaluation g D' input where
  lift := Ev.lift
  jet := Ev.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hWo, hzW, htag, hrep⟩ := Ev.locally_represented z (hsub hz)
    exact ⟨W, r, hWo, hzW, htag,
      fun w hw => hrep w ⟨hw.1, hsub hw.2⟩⟩

/-- Zero jets off the domain for an evaluation constructed from local coverage. -/
private lemma evaluationOfLocalCoverage_jet_zero {Tag : Type} {d : ℕ}
    (g : LiftedFunction Tag d) (D : Set ℂ) (input : ℂ → ComplexSpace d) (lift : Tag)
    (cover : ∀ z ∈ D, ∃ (W : Set ℂ) (r : g.Representative),
      IsOpen W ∧ z ∈ W ∧ g.tag r = lift ∧ ∀ w ∈ W ∩ D, input w ∈ g.domain r)
    (word : List (ComplexDerivativeSlot d)) (z : ℂ) (hz : z ∉ D) :
    (evaluationOfLocalCoverage g D input lift cover).jet word z = 0 := by
  dsimp only [evaluationOfLocalCoverage]
  exact dite_eq_right hz

/-- A coordinate of a normal prefix is reachable in the atlas tree. -/
private theorem normal_reachable {p : Fin m} {π : Space p.val} {V : PacketAtlas Tag F n b}
    (hN : NormalAtlas p π V) (sign : Bool) :
    reachableRawPrefix V.tree sign (Nat.le_of_lt p.isLt) π := by
  intro i
  have hj : i.val < m := lt_trans i.isLt p.isLt
  have hmem := hN.2 sign ⟨i.val, hj⟩ i.isLt
    (fun l : Fin i.val => π ⟨l.val, lt_trans l.isLt i.isLt⟩)
    (fun _ _ => congrArg π (Fin.ext rfl))
  exact hmem

/-- The factor roots form a valid pair in the raw product fiber at the product root. -/
private theorem prodFiber_root_mem {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂) (sign : Bool) :
    (π, π') ∈ prodFiber V₁ V₂ sign p.castSucc (π + π') := by
  have h1 := normal_reachable hN₁ sign
  have h2 := normal_reachable hN₂ sign
  have hmem : (π, π') ∈ rawPrefixProductFiber V₁.tree V₂.tree sign (Nat.le_of_lt p.isLt) (π + π') :=
    ⟨h1, h2, rfl⟩
  simpa [prodFiber, rawProductFiberFinset, PacketAtlas.coefficientFamily] using
    (finite_rawPrefixProductFiber V₁.tree V₂.tree sign (Nat.le_of_lt p.isLt) (π + π')).mem_toFinset.mpr hmem

/-- The evaluation domain of a product tail: at the root, the intersection of the two root
domains; elsewhere, the intersection over the raw product fiber of the factor domains. -/
private def prodEvalDomain {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    {S₁ S₂ : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₁ : TailEvalOn S₁ V₁ E) (L₂ : TailEvalOn S₂ V₂ E)
    (sign : Bool) (α : PacketLabel m) : Set ℂ :=
  if α = ⟨p.castSucc, π + π'⟩ then
    L₁.domain sign ⟨p.castSucc, π⟩ ∩ L₂.domain sign ⟨p.castSucc, π'⟩
  else
    ⋂ q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign α.1 α.2,
      L₁.domain sign ⟨α.1, q.val.1⟩ ∩ L₂.domain sign ⟨α.1, q.val.2⟩

private lemma prodEvalDomain_root {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    {S₁ S₂ : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₁ : TailEvalOn S₁ V₁ E) (L₂ : TailEvalOn S₂ V₂ E)
    (sign : Bool) :
    prodEvalDomain (p := p) (π := π) (π' := π') L₁ L₂ sign ⟨p.castSucc, π + π'⟩ =
      L₁.domain sign ⟨p.castSucc, π⟩ ∩ L₂.domain sign ⟨p.castSucc, π'⟩ := by
  dsimp only [prodEvalDomain]
  rw [ite_eq_left rfl]

private lemma prodEvalDomain_other {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    {S₁ S₂ : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₁ : TailEvalOn S₁ V₁ E) (L₂ : TailEvalOn S₂ V₂ E)
    (sign : Bool) (α : PacketLabel m) (hne : α ≠ ⟨p.castSucc, π + π'⟩) :
    prodEvalDomain (p := p) (π := π) (π' := π') L₁ L₂ sign α =
      ⋂ q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign α.1 α.2,
        L₁.domain sign ⟨α.1, q.val.1⟩ ∩ L₂.domain sign ⟨α.1, q.val.2⟩ := by
  dsimp only [prodEvalDomain]
  rw [ite_eq_right hne]

private lemma prodEvalDomain_subset_left {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    {S₁ S₂ : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₁ : TailEvalOn S₁ V₁ E) (L₂ : TailEvalOn S₂ V₂ E)
    (sign : Bool) (α : PacketLabel m) (hne : α ≠ ⟨p.castSucc, π + π'⟩)
    (q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign α.1 α.2) :
    prodEvalDomain (p := p) (π := π) (π' := π') L₁ L₂ sign α ⊆ L₁.domain sign ⟨α.1, q.val.1⟩ := by
  rw [prodEvalDomain_other L₁ L₂ sign α hne]
  intro z hz
  exact (Set.mem_iInter.mp hz q).1

private lemma prodEvalDomain_subset_right {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    {S₁ S₂ : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₁ : TailEvalOn S₁ V₁ E) (L₂ : TailEvalOn S₂ V₂ E)
    (sign : Bool) (α : PacketLabel m) (hne : α ≠ ⟨p.castSucc, π + π'⟩)
    (q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign α.1 α.2) :
    prodEvalDomain (p := p) (π := π) (π' := π') L₁ L₂ sign α ⊆ L₂.domain sign ⟨α.1, q.val.2⟩ := by
  rw [prodEvalDomain_other L₁ L₂ sign α hne]
  intro z hz
  exact (Set.mem_iInter.mp hz q).2

/-- The chosen lift of a product tail label. -/
private def prodLabelLift {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {T : PacketTest F n b W} (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m) : Tag :=
  if h : α.1.val < m then E.lift sign ⟨α.1.val, h⟩ else E.terminalLift sign

private lemma prodLabelLift_castSucc {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {T : PacketTest F n b W} (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (β : Space j.val) :
    prodLabelLift E sign ⟨j.castSucc, β⟩ = E.lift sign j := by
  dsimp only [prodLabelLift]
  have hlt : (⟨j.castSucc, β⟩ : PacketLabel m).1.val < m := j.isLt
  rw [dite_eq_left hlt]
  exact congrArg (E.lift sign) (Fin.ext rfl)

private lemma prodLabelLift_leaf {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {T : PacketTest F n b W} (E : PacketEvaluation C T) (sign : Bool) (ν : Space m) :
    prodLabelLift E sign (PacketLabel.leaf m ν) = E.terminalLift sign := by
  dsimp only [prodLabelLift, PacketLabel.leaf]
  have hge : ¬((Fin.last m).val < m) := by simp
  rw [dite_eq_right hge]

private lemma factor_lift_left {C : PacketCore Tag F n b} {V₁ : PacketAtlas Tag F n b}
    {S₁ : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₁ : TailEvalOn S₁ V₁ E)
    (sign : Bool) (d : Fin (m + 1)) :
    ∀ μ : Space d.val, (L₁.raw sign ⟨d, μ⟩).lift = prodLabelLift E sign ⟨d, μ⟩ := by
  induction d using Fin.lastCases with
  | last =>
      intro μ
      have hleaf : (⟨Fin.last m, μ⟩ : PacketLabel m) = PacketLabel.leaf m μ := rfl
      rw [hleaf, L₁.terminal_lift sign μ, prodLabelLift_leaf]
  | cast j =>
      intro μ
      rw [L₁.lift sign j μ, prodLabelLift_castSucc]

private lemma factor_lift_right {C : PacketCore Tag F n b} {V₂ : PacketAtlas Tag F n b}
    {S₂ : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₂ : TailEvalOn S₂ V₂ E)
    (sign : Bool) (d : Fin (m + 1)) :
    ∀ μ : Space d.val, (L₂.raw sign ⟨d, μ⟩).lift = prodLabelLift E sign ⟨d, μ⟩ := by
  induction d using Fin.lastCases with
  | last =>
      intro μ
      have hleaf : (⟨Fin.last m, μ⟩ : PacketLabel m) = PacketLabel.leaf m μ := rfl
      rw [hleaf, L₂.terminal_lift sign μ, prodLabelLift_leaf]
  | cast j =>
      intro μ
      rw [L₂.lift sign j μ, prodLabelLift_castSucc]

/-- Evaluation of a product of lifted functions from evaluations of the factors. -/
private def liftedMulEvaluation {d : ℕ} {f g : LiftedFunction Tag d}
    {D₁ D₂ D : Set ℂ} {input : ℂ → ComplexSpace d} {lift : Tag}
    (E₁ : LiftedEvaluation f D₁ input) (E₂ : LiftedEvaluation g D₂ input)
    (h₁ : E₁.lift = lift) (h₂ : E₂.lift = lift)
    (hsub : D ⊆ D₁ ∩ D₂) :
    LiftedEvaluation (liftedMul f g) D input := by
  classical
  apply evaluationOfLocalCoverage _ D input lift
  intro z hz
  have hz' := hsub hz
  obtain ⟨W₁, r₁, hW₁, hzW₁, htag₁, hrep₁⟩ := E₁.locally_represented z hz'.1
  obtain ⟨W₂, r₂, hW₂, hzW₂, htag₂, hrep₂⟩ := E₂.locally_represented z hz'.2
  let r : AddRep f g := {
    lift := lift
    repF := r₁
    repG := r₂
    coherentF := htag₁.trans h₁
    coherentG := htag₂.trans h₂ }
  refine ⟨W₁ ∩ W₂, r, hW₁.inter hW₂, ⟨hzW₁, hzW₂⟩, rfl, ?_⟩
  intro w hw
  have hw₁ := hrep₁ w ⟨hw.1.1, (hsub hw.2).1⟩
  have hw₂ := hrep₂ w ⟨hw.1.2, (hsub hw.2).2⟩
  exact ⟨hw₁.1, hw₂.1⟩

/-- The evaluation of the product root raw from the factor root evaluations. -/
private def prodAtlasRootEval {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    (V₁ V₂ : PacketAtlas Tag F n b)
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {S₁ S₂ : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₁ : TailEvalOn S₁ V₁ E) (L₂ : TailEvalOn S₂ V₂ E)
    (sign : Bool) :
    LiftedEvaluation ((productAtlas hN₁ hN₂).raw sign ⟨p.castSucc, π + π'⟩)
      (prodEvalDomain (p := p) (π := π) (π' := π') L₁ L₂ sign ⟨p.castSucc, π + π'⟩) T.input := by
  have hraw := (productAtlas_spec hN₁ hN₂).2.1 sign
  have Emul := liftedMulEvaluation
    (L₁.raw sign ⟨p.castSucc, π⟩) (L₂.raw sign ⟨p.castSucc, π'⟩)
    (L₁.lift sign p π) (L₂.lift sign p π')
    (prodEvalDomain_root (p := p) (π := π) (π' := π') L₁ L₂ sign).subset
  exact (hraw.symm ▸ Emul)

private lemma prodAtlasRootEval_lift {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    (V₁ V₂ : PacketAtlas Tag F n b)
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {S₁ S₂ : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₁ : TailEvalOn S₁ V₁ E) (L₂ : TailEvalOn S₂ V₂ E)
    (sign : Bool) :
    (prodAtlasRootEval V₁ V₂ hN₁ hN₂ L₁ L₂ sign).lift = E.lift sign p := by
  dsimp only [prodAtlasRootEval]
  rw [liftedEvaluation_cast_fn_lift]
  rfl

private lemma prodAtlasRootEval_jet_zero {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    (V₁ V₂ : PacketAtlas Tag F n b)
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {S₁ S₂ : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₁ : TailEvalOn S₁ V₁ E) (L₂ : TailEvalOn S₂ V₂ E)
    (sign : Bool) (word : List (ComplexDerivativeSlot (n + k)))
    (z : ℂ) (hz : z ∉ prodEvalDomain (p := p) (π := π) (π' := π') L₁ L₂ sign ⟨p.castSucc, π + π'⟩) :
    (prodAtlasRootEval V₁ V₂ hN₁ hN₂ L₁ L₂ sign).jet word z = 0 := by
  dsimp only [prodAtlasRootEval]
  rw [liftedEvaluation_cast_fn_jet]
  dsimp only [liftedMulEvaluation]
  exact evaluationOfLocalCoverage_jet_zero _ _ _ _ _ word z hz

/-- The evaluation of a non-root product raw from the factor fiber evaluations. -/
private def prodAtlasOtherEval {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    (V₁ V₂ : PacketAtlas Tag F n b)
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {S₁ S₂ : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₁ : TailEvalOn S₁ V₁ E) (L₂ : TailEvalOn S₂ V₂ E)
    (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val) (hne : (⟨d, μ⟩ : PacketLabel m) ≠ ⟨p.castSucc, π + π'⟩) :
    LiftedEvaluation ((productAtlas hN₁ hN₂).raw sign ⟨d, μ⟩)
      (prodEvalDomain (p := p) (π := π) (π' := π') L₁ L₂ sign ⟨d, μ⟩) T.input := by
  have hraw := (productAtlas_spec hN₁ hN₂).2.2 sign d μ hne
  let lift := prodLabelLift E sign ⟨d, μ⟩
  let left := fun q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign d μ =>
    liftedEvaluation_restrict (L₁.raw sign ⟨d, q.val.1⟩)
      (prodEvalDomain_subset_left L₁ L₂ sign ⟨d, μ⟩ hne q)
  let right := fun q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign d μ =>
    liftedEvaluation_restrict (L₂.raw sign ⟨d, q.val.2⟩)
      (prodEvalDomain_subset_right L₁ L₂ sign ⟨d, μ⟩ hne q)
  have hleft : ∀ q, (left q).lift = lift := by
    intro q
    exact factor_lift_left L₁ sign d q.val.1
  have hright : ∀ q, (right q).lift = lift := by
    intro q
    exact factor_lift_right L₂ sign d q.val.2
  have Eprod := rawProductEvaluation
    V₁.coefficientFamily V₂.coefficientFamily sign d μ
    (prodEvalDomain L₁ L₂ sign ⟨d, μ⟩) T.input lift left right hleft hright
  exact (hraw.symm ▸ Eprod)

private lemma prodAtlasOtherEval_lift {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    (V₁ V₂ : PacketAtlas Tag F n b)
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {S₁ S₂ : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₁ : TailEvalOn S₁ V₁ E) (L₂ : TailEvalOn S₂ V₂ E)
    (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val) (hne : (⟨d, μ⟩ : PacketLabel m) ≠ ⟨p.castSucc, π + π'⟩) :
    (prodAtlasOtherEval V₁ V₂ hN₁ hN₂ L₁ L₂ sign d μ hne).lift = prodLabelLift E sign ⟨d, μ⟩ := by
  dsimp only [prodAtlasOtherEval]
  rw [liftedEvaluation_cast_fn_lift]
  rfl

private lemma prodAtlasOtherEval_jet_zero {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    (V₁ V₂ : PacketAtlas Tag F n b)
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {S₁ S₂ : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₁ : TailEvalOn S₁ V₁ E) (L₂ : TailEvalOn S₂ V₂ E)
    (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val) (hne : (⟨d, μ⟩ : PacketLabel m) ≠ ⟨p.castSucc, π + π'⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (z : ℂ) (hz : z ∉ prodEvalDomain (p := p) (π := π) (π' := π') L₁ L₂ sign ⟨d, μ⟩) :
    (prodAtlasOtherEval V₁ V₂ hN₁ hN₂ L₁ L₂ sign d μ hne).jet word z = 0 := by
  dsimp only [prodAtlasOtherEval]
  rw [liftedEvaluation_cast_fn_jet]
  dsimp only [rawProductEvaluation]
  exact evaluationOfLocalCoverage_jet_zero _ _ _ _ _ word z hz

/-- The raw evaluation of the product atlas at every label. -/
private def prodAtlasEval {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    (V₁ V₂ : PacketAtlas Tag F n b)
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {S₁ S₂ : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₁ : TailEvalOn S₁ V₁ E) (L₂ : TailEvalOn S₂ V₂ E)
    (sign : Bool) (α : PacketLabel m) :
    LiftedEvaluation ((productAtlas hN₁ hN₂).raw sign α)
      (prodEvalDomain (p := p) (π := π) (π' := π') L₁ L₂ sign α) T.input :=
  if hroot : α = ⟨p.castSucc, π + π'⟩ then
    hroot.symm ▸ prodAtlasRootEval V₁ V₂ hN₁ hN₂ L₁ L₂ sign
  else
    prodAtlasOtherEval V₁ V₂ hN₁ hN₂ L₁ L₂ sign α.1 α.2 hroot

private lemma prodAtlasEval_lift_castSucc {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    (V₁ V₂ : PacketAtlas Tag F n b)
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {S₁ S₂ : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₁ : TailEvalOn S₁ V₁ E) (L₂ : TailEvalOn S₂ V₂ E)
    (sign : Bool) (j : Fin m) (α : Space j.val) :
    (prodAtlasEval V₁ V₂ hN₁ hN₂ L₁ L₂ sign ⟨j.castSucc, α⟩).lift = E.lift sign j := by
  dsimp only [prodAtlasEval]
  by_cases hroot : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, π + π'⟩
  · rw [dite_eq_left hroot]
    have hj : p = j := (Fin.castSucc_inj.mp (congrArg Sigma.fst hroot)).symm
    subst hj
    cases hroot
    rw [prodAtlasRootEval_lift]
  · rw [dite_eq_right hroot]
    rw [prodAtlasOtherEval_lift]
    exact prodLabelLift_castSucc E sign j α

private lemma prodAtlasEval_lift_leaf {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    (V₁ V₂ : PacketAtlas Tag F n b)
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {S₁ S₂ : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₁ : TailEvalOn S₁ V₁ E) (L₂ : TailEvalOn S₂ V₂ E)
    (sign : Bool) (ν : Space m) :
    (prodAtlasEval V₁ V₂ hN₁ hN₂ L₁ L₂ sign (PacketLabel.leaf m ν)).lift = E.terminalLift sign := by
  dsimp only [prodAtlasEval]
  have hne : (PacketLabel.leaf m ν) ≠ (⟨p.castSucc, π + π'⟩ : PacketLabel m) := by
    intro h
    have hv := congrArg (fun γ : PacketLabel m => γ.1.val) h
    simp only [PacketLabel.leaf, Fin.val_last, Fin.val_castSucc] at hv
    exact absurd hv.symm (Nat.ne_of_lt p.isLt)
  rw [dite_eq_right hne]
  rw [prodAtlasOtherEval_lift]
  exact prodLabelLift_leaf E sign ν

private lemma prodAtlasEval_jet_zero {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    (V₁ V₂ : PacketAtlas Tag F n b)
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {S₁ S₂ : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₁ : TailEvalOn S₁ V₁ E) (L₂ : TailEvalOn S₂ V₂ E)
    (sign : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k)))
    (z : ℂ) (hz : z ∉ prodEvalDomain (p := p) (π := π) (π' := π') L₁ L₂ sign α) :
    (prodAtlasEval V₁ V₂ hN₁ hN₂ L₁ L₂ sign α).jet word z = 0 := by
  dsimp only [prodAtlasEval]
  by_cases hroot : α = ⟨p.castSucc, π + π'⟩
  · rw [dite_eq_left hroot]
    cases hroot
    exact prodAtlasRootEval_jet_zero V₁ V₂ hN₁ hN₂ L₁ L₂ sign word z hz
  · rw [dite_eq_right hroot]
    exact prodAtlasOtherEval_jet_zero V₁ V₂ hN₁ hN₂ L₁ L₂ sign α.1 α.2 _ word z hz

private lemma factorLabel_mem (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    (R : PacketRequest m n k b) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hmem : (sign, ⟨j.castSucc, α⟩) ∈ R.labels)
    {q : Space j.val × Space j.val}
    (hq : q ∈ prodFiber V₁ V₂ sign j.castSucc α) :
    (sign, (⟨j.castSucc, if left then q.1 else q.2⟩ : PacketLabel m)) ∈
      (factorRequest V₁ V₂ left R).labels := by
  rw [factorRequest, factorListedLabels, Finset.mem_biUnion]
  refine ⟨(sign, ⟨j.castSucc, α⟩), hmem, ?_⟩
  rw [Finset.mem_image]
  exact ⟨q, hq, rfl⟩

private lemma factorUse_mem (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    (R : PacketRequest m n k b) {u : PacketDomainUse m} (hu : u ∈ R.domainUses)
    (hbg : u.backgroundNode = none) {q : Space u.label.1.val × Space u.label.1.val}
    (hq : q ∈ prodFiber V₁ V₂ u.sign u.label.1 u.label.2)
    (p : Fin m) (π : Space p.val) :
    { u with label := ⟨u.label.1, if left then q.1 else q.2⟩ } ∈
      (tailRequested p π (factorRequest V₁ V₂ left R)).domainUses := by
  change _ ∈ (factorRequest V₁ V₂ left R).domainUses
  apply List.mem_append_left
  rw [List.mem_flatMap]
  refine ⟨u, hu, ?_⟩
  rw [hbg]
  dsimp only
  rw [List.mem_map]
  exact ⟨q, Finset.mem_toList.mpr hq, rfl⟩

/- Proof sketch. Domains: at the root `L₁.domain ∩ L₂.domain` of the two roots; at another
label the intersection over the (finite) fiber of the factor domains (`Set.univ` for an
empty fiber, where the raw is the empty sum). Raws: `PacketCalculus.rawProductEvaluation`
of the factor evaluations restricted to that domain (`liftedEvaluation_restrict`), lift
`E.lift sign j` (the factors' `lift`), rewritten along `productAtlas_spec`; at the root
the evaluation of `liftedMul` from the two root evaluations; jets set to `0` off the domain.
`requested`: a requested product label has its fiber labels in the factor requests
(`factorRequest`, `Finset.mem_biUnion`), whose evaluations cover the room; the roots are
in both factor requested parts. `domain_uses`: a guarded product use at `⟨d, μ⟩` has the
fiber uses in the factor requests, with the same owner and region (`factorRequest`). -/
/-- Evaluations of two normalized factor atlases on the same selected test
give the actual product evaluation on the requested part.
Source: 04-calculus.tex:93 to 04-calculus.tex:109 and 04-calculus.tex:245 to 04-calculus.tex:268. -/
theorem productEvaluation_of_atlases_exists {C : PacketCore Tag F n b} {p : Fin m}
    {π π' : Space p.val} (V₁ V₂ : PacketAtlas Tag F n b)
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    (R : PacketRequest m n k b) {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T}
    (L₁ : TailEvalOn (tailRequested p π (factorRequest V₁ V₂ true R)) V₁ E)
    (L₂ : TailEvalOn (tailRequested p π' (factorRequest V₁ V₂ false R)) V₂ E) :
    ∃ L : TailEvalOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) E,
      ProductEvalSpec hN₁ hN₂ L₁ L₂ L ∧ ProductEvalDomains hN₁ hN₂ L₁ L₂ L := by
  obtain ⟨H, late, pay⟩ := exists_path_threshold_of_eventually T.path
    (L₁.coverage_ready.and L₂.coverage_ready)
  let L_prod : TailEvalOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) E := {
    room := ⟨L₁.room.ordinary, L₁.room.path, L₁.room.angles⟩
    coverageThreshold := H
    coverage_ready := late
    domain := prodEvalDomain (p := p) (π := π) (π' := π') L₁ L₂
    domain_open := fun sign α => by
      unfold prodEvalDomain
      split_ifs
      · exact (L₁.domain_open _ _).inter (L₂.domain_open _ _)
      · exact isOpen_iInter_of_finite fun _ => (L₁.domain_open _ _).inter (L₂.domain_open _ _)
    raw := fun sign α => prodAtlasEval V₁ V₂ hN₁ hN₂ L₁ L₂ sign α
    lift := fun sign j α => prodAtlasEval_lift_castSucc V₁ V₂ hN₁ hN₂ L₁ L₂ sign j α
    terminal_lift := fun sign ν => prodAtlasEval_lift_leaf V₁ V₂ hN₁ hN₂ L₁ L₂ sign ν
    requested := by
      intro sign j α hα
      have hα' : (sign, ⟨j.castSucc, α⟩) ∈ R.labels ∪
          {(true, ⟨p.castSucc, π + π'⟩), (false, ⟨p.castSucc, π + π'⟩)} := hα
      rw [Finset.mem_union] at hα'
      have hspec_cases : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, π + π'⟩ ∨
          (sign, ⟨j.castSucc, α⟩) ∈ R.labels := by
        rcases hα' with hR | hroot
        · exact Or.inr hR
        · rw [Finset.mem_insert, Finset.mem_singleton] at hroot
          rcases hroot with h | h
          · exact Or.inl (congrArg Prod.snd h)
          · exact Or.inl (congrArg Prod.snd h)
      rcases hspec_cases with hspec | hR
      · have hj : p = j := (Fin.castSucc_inj.mp (congrArg Sigma.fst hspec)).symm
        subst hj
        cases hspec
        rw [prodEvalDomain_root L₁ L₂ sign]
        intro z hz
        have hL1 := L₁.requested sign p π (tailRequested_root p π _ sign) ⟨hz.1, hz.2.1, (pay z.re hz.2.2).1⟩
        have hL2 := L₂.requested sign p π' (tailRequested_root p π' _ sign) ⟨hz.1, hz.2.1, (pay z.re hz.2.2).2⟩
        exact ⟨hL1, hL2⟩
      · by_cases hspec : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, π + π'⟩
        · have hj : p = j := (Fin.castSucc_inj.mp (congrArg Sigma.fst hspec)).symm
          subst hj
          cases hspec
          rw [prodEvalDomain_root L₁ L₂ sign]
          intro z hz
          have hL1 := L₁.requested sign p π (tailRequested_root p π _ sign) ⟨hz.1, hz.2.1, (pay z.re hz.2.2).1⟩
          have hL2 := L₂.requested sign p π' (tailRequested_root p π' _ sign) ⟨hz.1, hz.2.1, (pay z.re hz.2.2).2⟩
          exact ⟨hL1, hL2⟩
        · rw [prodEvalDomain_other L₁ L₂ sign ⟨j.castSucc, α⟩ hspec]
          intro z hz
          rw [Set.mem_iInter]
          intro q
          have hq_mem : q.val ∈ prodFiber V₁ V₂ sign j.castSucc α := q.property
          have h1 := factorLabel_mem V₁ V₂ true R sign j α hR hq_mem
          have h2 := factorLabel_mem V₁ V₂ false R sign j α hR hq_mem
          have h1' : (sign, (⟨j.castSucc, q.val.1⟩ : PacketLabel m)) ∈
              (tailRequested p π (factorRequest V₁ V₂ true R)).labels :=
            Finset.mem_union_left _ h1
          have h2' : (sign, (⟨j.castSucc, q.val.2⟩ : PacketLabel m)) ∈
              (tailRequested p π' (factorRequest V₁ V₂ false R)).labels :=
            Finset.mem_union_left _ h2
          exact ⟨L₁.requested sign j q.val.1 h1' ⟨hz.1, hz.2.1, (pay z.re hz.2.2).1⟩, L₂.requested sign j q.val.2 h2' ⟨hz.1, hz.2.1, (pay z.re hz.2.2).2⟩⟩
    domain_uses := by
      intro u hu hbg hguard
      have hu_uses : u ∈ R.domainUses := hu
      rcases u with ⟨usign, ⟨ud, uμ⟩, ubg, uown, ureg⟩
      dsimp only at hu_uses hbg hguard ⊢
      by_cases hspec : (⟨ud, uμ⟩ : PacketLabel m) = ⟨p.castSucc, π + π'⟩
      · have hd : p.castSucc = ud := (congrArg Sigma.fst hspec).symm
        subst hd
        cases hspec
        rw [prodEvalDomain_root L₁ L₂ usign]
        have hroot_fib : (π, π') ∈ prodFiber V₁ V₂ usign p.castSucc (π + π') :=
          prodFiber_root_mem hN₁ hN₂ usign
        have hu1 := factorUse_mem V₁ V₂ true R hu_uses hbg hroot_fib p π
        have hu2 := factorUse_mem V₁ V₂ false R hu_uses hbg hroot_fib p π'
        intro z hz
        have h1 := L₁.domain_uses { sign := usign, label := ⟨p.castSucc, π⟩, backgroundNode := ubg, owner := uown, region := ureg } hu1 hbg hguard ⟨hz.1, hz.2.1, (pay z.re hz.2.2).1⟩
        have h2 := L₂.domain_uses { sign := usign, label := ⟨p.castSucc, π'⟩, backgroundNode := ubg, owner := uown, region := ureg } hu2 hbg hguard ⟨hz.1, hz.2.1, (pay z.re hz.2.2).2⟩
        exact ⟨h1, h2⟩
      · rw [prodEvalDomain_other L₁ L₂ usign ⟨ud, uμ⟩ hspec]
        intro z hz
        rw [Set.mem_iInter]
        intro q
        have hq_mem : q.val ∈ prodFiber V₁ V₂ usign ud uμ := q.property
        have hu1 := factorUse_mem V₁ V₂ true R hu_uses hbg hq_mem p π
        have hu2 := factorUse_mem V₁ V₂ false R hu_uses hbg hq_mem p π'
        exact ⟨L₁.domain_uses { sign := usign, label := ⟨ud, q.val.1⟩, backgroundNode := ubg, owner := uown, region := ureg } hu1 hbg hguard ⟨hz.1, hz.2.1, (pay z.re hz.2.2).1⟩,
               L₂.domain_uses { sign := usign, label := ⟨ud, q.val.2⟩, backgroundNode := ubg, owner := uown, region := ureg } hu2 hbg hguard ⟨hz.1, hz.2.1, (pay z.re hz.2.2).2⟩⟩
  }
  refine ⟨L_prod, ?_, ⟨fun sign => prodEvalDomain_root L₁ L₂ sign,
    fun sign d μ hne => prodEvalDomain_other L₁ L₂ sign ⟨d, μ⟩ hne⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro sign z hz
    have hdom : L_prod.domain sign ⟨p.castSucc, π + π'⟩ =
        L₁.domain sign ⟨p.castSucc, π⟩ ∩ L₂.domain sign ⟨p.castSucc, π'⟩ :=
      prodEvalDomain_root L₁ L₂ sign
    rw [hdom] at hz
    exact hz
  · intro sign d μ hne z hz q hq
    have hdom : L_prod.domain sign ⟨d, μ⟩ =
        ⋂ q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign d μ,
          L₁.domain sign ⟨d, q.val.1⟩ ∩ L₂.domain sign ⟨d, q.val.2⟩ :=
      prodEvalDomain_other L₁ L₂ sign ⟨d, μ⟩ hne
    rw [hdom] at hz
    exact (Set.mem_iInter.mp hz ⟨q, hq⟩)
  · intro sign α word z hz
    exact prodAtlasEval_jet_zero V₁ V₂ hN₁ hN₂ L₁ L₂ sign α word z hz

/-- Factor evaluations give an evaluation of the product tail on its requested part.
Source: 04-calculus.tex:93 to 04-calculus.tex:109 and 04-calculus.tex:245 to 04-calculus.tex:268. -/
theorem productEvaluation_exists {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)
    (R : PacketRequest m n k b) {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T}
    (L₁ : TailEvalOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas E)
    (L₂ : TailEvalOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas E) :
    ∃ L : TailEvalOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) E,
      ProductEvalSpec hN₁ hN₂ L₁ L₂ L ∧ ProductEvalDomains hN₁ hN₂ L₁ L₂ L :=
  productEvaluation_of_atlases_exists T₁.atlas T₂.atlas hN₁ hN₂ R L₁ L₂

end Hilbert16.OwningSymbols
