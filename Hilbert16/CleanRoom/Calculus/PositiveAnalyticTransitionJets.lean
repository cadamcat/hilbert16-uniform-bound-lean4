import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwning
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Transition remainders as derivatives of one function

At a point of a band room, the differentiated transition remainder of an evaluation is the
independent derivative of a single function: the parent minus the children weighted by the
exponential of the current scale, all read at representatives of the evaluation's own
determinations on one open room.
Source: `03-separation.tex:132–147`; `04-calculus.tex:95–109,291–306`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The jet of a child weighted by the current scale is the Leibniz sum of the weight jet of
the evaluation and the child's jets. -/
theorem weightedChild_jet (E : PacketEvaluation C T) (sign : Bool) (band : Fin m) (c : ℝ)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign band).domain)
    (room : CurrentRoom C sign band) (htag : room.lift = E.lift sign band)
    {W : Set (ComplexSpace (n + k))} (hW : IsOpen W) (hxW : T.input z ∈ W)
    (hWroom : W ⊆ room.domain) {child : ComplexSpace (n + k) → ℂ}
    (hchild : ContDiffOn ℝ (⊤ : ℕ∞) child W) (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word
        (fun x => Complex.exp (-(c : ℂ) * room.scaleValue band x) * child x) (T.input z) =
      ((wordSplits word).map fun qp =>
        transitionWeightJet E sign band c qp.1 z *
          complexIndependentJet qp.2 child (T.input z)).sum := by
  have hweight : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => Complex.exp (-(c : ℂ) * room.scaleValue band x)) W :=
    ((contDiffOn_const.mul (room.scale_smooth band)).cexp).mono hWroom
  rw [complexIndependentJet_mul_all_explicit word _ child W hW
    (smooth_jets_differentiable _ W hW hweight) (smooth_jets_differentiable _ W hW hchild)
    (T.input z) hxW]
  apply congrArg List.sum
  apply List.map_congr_left
  intro qp _
  rw [transitionWeightJet_eq_complexIndependentJet E sign band c qp.1 hz room
    (hWroom hxW) htag]

/-- **The transition remainder of an evaluation as one derivative.** On an open room inside a
current band room of a second evaluation with the same current logarithm jets, with the parent
and the retained children given by functions whose jets are the evaluation's jets at the
point, every differentiated transition remainder is the derivative of the parent minus the
children weighted by the room's current scale.
Source: `03-separation.tex:132–147`; `04-calculus.tex:95–109,291–306`. -/
theorem transitionRemainderJet_eq_of_weights {C' : PacketCore Tag F n b}
    (E : PacketEvaluation C T) (E' : PacketEvaluation C' T) (t : TransitionRequest m)
    (terms : Finset ℝ) {z : ℂ} (hz : z ∈ (T.geometry.room t.sign t.band).domain)
    (hlog : ∀ u, (E.logarithm t.sign t.band t.band).jet u z =
      (E'.logarithm t.sign t.band t.band).jet u z)
    (room : CurrentRoom C' t.sign t.band) (htag : room.lift = E'.lift t.sign t.band)
    {W : Set (ComplexSpace (n + k))} (hW : IsOpen W) (hxW : T.input z ∈ W)
    (hWroom : W ⊆ room.domain)
    {parent : ComplexSpace (n + k) → ℂ} {child : ℝ → ComplexSpace (n + k) → ℂ}
    (hparent : ContDiffOn ℝ (⊤ : ℕ∞) parent W)
    (hchild : ∀ c ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞) (child c) W)
    (hparent_jet : ∀ w, (E.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet w z =
      complexIndependentJet w parent (T.input z))
    (hchild_jet : ∀ c ∈ terms, ∀ w,
      (E.raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet w z =
        complexIndependentJet w (child c) (T.input z))
    (word : List (ComplexDerivativeSlot (n + k))) :
    transitionRemainderJet E t terms word z =
      complexIndependentJet word (fun x => parent x - ∑ c ∈ terms,
        Complex.exp (-(c : ℂ) * room.scaleValue t.band x) * child c x) (T.input z) := by
  classical
  have hweighted : ∀ c ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => Complex.exp (-(c : ℂ) * room.scaleValue t.band x) * child c x) W :=
    fun c hc => (((contDiffOn_const.mul (room.scale_smooth t.band)).cexp).mono hWroom).mul
      (hchild c hc)
  rw [remainder_jet_expand parent terms
    (fun c x => Complex.exp (-(c : ℂ) * room.scaleValue t.band x) * child c x) word W hW
    (smooth_jets_differentiable _ W hW hparent)
    (fun c hc => smooth_jets_differentiable _ W hW (hweighted c hc)) (T.input z) hxW]
  unfold transitionRemainderJet
  congr 1
  · exact hparent_jet word
  · apply Finset.sum_congr rfl
    intro c hc
    rw [weightedChild_jet E' t.sign t.band c hz room htag hW hxW hWroom (hchild c hc) word]
    apply congrArg List.sum
    apply List.map_congr_left
    intro qp _
    rw [hchild_jet c hc qp.2,
      transitionWeightJet_congr_logarithm E E' t.sign t.band c qp.1 z hlog]

/-- The transition remainder of an evaluation as one derivative, with its own current room.
Source: `03-separation.tex:132–147`; `04-calculus.tex:95–109,291–306`. -/
theorem transitionRemainderJet_eq (E : PacketEvaluation C T) (t : TransitionRequest m)
    (terms : Finset ℝ) {z : ℂ} (hz : z ∈ (T.geometry.room t.sign t.band).domain)
    (room : CurrentRoom C t.sign t.band) (htag : room.lift = E.lift t.sign t.band)
    {W : Set (ComplexSpace (n + k))} (hW : IsOpen W) (hxW : T.input z ∈ W)
    (hWroom : W ⊆ room.domain)
    {parent : ComplexSpace (n + k) → ℂ} {child : ℝ → ComplexSpace (n + k) → ℂ}
    (hparent : ContDiffOn ℝ (⊤ : ℕ∞) parent W)
    (hchild : ∀ c ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞) (child c) W)
    (hparent_jet : ∀ w, (E.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet w z =
      complexIndependentJet w parent (T.input z))
    (hchild_jet : ∀ c ∈ terms, ∀ w,
      (E.raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet w z =
        complexIndependentJet w (child c) (T.input z))
    (word : List (ComplexDerivativeSlot (n + k))) :
    transitionRemainderJet E t terms word z =
      complexIndependentJet word (fun x => parent x - ∑ c ∈ terms,
        Complex.exp (-(c : ℂ) * room.scaleValue t.band x) * child c x) (T.input z) :=
  transitionRemainderJet_eq_of_weights E E t terms hz (fun _ => rfl) room htag hW hxW hWroom
    hparent hchild hparent_jet hchild_jet word

#print axioms weightedChild_jet
#print axioms transitionRemainderJet_eq_of_weights
#print axioms transitionRemainderJet_eq

end Hilbert16.CleanRoom.PositiveAnalytic
