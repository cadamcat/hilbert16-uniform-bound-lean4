import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Tails
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.BandBounds
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.BandEvaluation
/-! # Owning transitions depend on the parent and child functions -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {S R : PacketRequest m n k b}
    {V W : PacketAtlas Tag F n b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (L : ∀ a, TailEvalOn S V (E a)) (d : ℕ)
    (hraw : ∀ sign (α : PacketLabel m), α.1.val ≤ d → W.raw sign α = V.raw sign α)
    (hlabels : ∀ sign (α : PacketLabel m), (sign, α) ∈ S.labels → α.1.val ≤ d)
    (huses : ∀ u ∈ S.domainUses, u.label.1.val ≤ d)

/-- Transport a transition using only the current child set and the raw
functions of the parent and its immediate children. -/
def bandTransitionTransport (t : TransitionRequest m) (H : RateThreshold m) (K : ℝ)
    (ht : t.band.val + 1 ≤ d)
    (hc : W.tree.children t.sign t.band t.prefixValues =
      V.tree.children t.sign t.band t.prefixValues)
    (Q : Hilbert16.OwningSymbols.TailTransitionOn S V A E L t H K) :
    Hilbert16.OwningSymbols.TailTransitionOn S W A E
      (fun a => bandEvalTransport d (L a) hraw hlabels huses) t H K := by
  let tr : PrefixTruncation W.tree t.sign t.band t.prefixValues t.budget := {
    cutoff := Q.truncation.cutoff
    deeper := Q.truncation.deeper
    terms := Q.truncation.terms
    exact_terms := fun a => by rw [hc]; exact Q.truncation.exact_terms a }
  refine {
    truncation := tr
    truncation_terms := Q.truncation_terms
    remainder := Q.remainder
    local_remainder := ?_
    estimate := Q.estimate }
  intro a z hz
  have hp : W.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ =
      V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ :=
    hraw t.sign _ ((Nat.le_succ t.band.val).trans ht)
  have hch (r : Q.truncation.terms) :
      W.raw t.sign (PacketLabel.child t.band t.prefixValues r.val) =
        V.raw t.sign (PacketLabel.child t.band t.prefixValues r.val) :=
    hraw t.sign _ ht
  let formula (fp : LiftedFunction Tag (n + k))
      (fc : Q.truncation.terms → LiftedFunction Tag (n + k)) : Prop :=
    ∃ (U : Set (ComplexSpace (n + k))) (parent : fp.Representative)
      (child : ∀ r, (fc r).Representative)
      (rate : (C.logarithm t.sign t.band t.band).Representative),
      IsOpen U ∧ (A.test a).input z ∈ U ∧ U ⊆ fp.domain parent ∧
      fp.tag parent = (E a).lift t.sign t.band ∧
      (∀ r, U ⊆ (fc r).domain (child r) ∧
        (fc r).tag (child r) =
          ((L a).raw t.sign (PacketLabel.child t.band t.prefixValues r.val)).lift) ∧
      U ⊆ (C.logarithm t.sign t.band t.band).domain rate ∧
      (C.logarithm t.sign t.band t.band).tag rate = (E a).lift t.sign t.band ∧
      ∀ word, Q.remainder a word z = complexIndependentJet word (fun x =>
        fp.value parent x - ∑ r : Q.truncation.terms,
          Complex.exp (-(r.val : ℂ) *
            Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
            (fc r).value (child r) x) ((A.test a).input z)
  have he : formula (W.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩)
      (fun r => W.raw t.sign (PacketLabel.child t.band t.prefixValues r.val)) =
      formula (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩)
      (fun r => V.raw t.sign (PacketLabel.child t.band t.prefixValues r.val)) :=
    congrArg₂ formula hp (funext hch)
  exact he.mpr (Q.local_remainder a z hz)

end Hilbert16.RetestCompatibility.DerivativePassive
