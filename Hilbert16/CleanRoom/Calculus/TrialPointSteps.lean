import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.Targets
/-! # The transitions at the marked trial points

A finite family of sheet trials supplies its transition estimates at the
recorded point of each trial. Source: `04-calculus.tex:95–109,494–537,839–855`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- The transition of an atlas at a clear point on the owning fringe, with a
truncation whose terms lie below one more than the budget. The trimmed sum
keeps the nonnegative terms.
Source: `03-separation.tex:132–147`; `04-calculus.tex:95–109,280–306,494–537`. -/
def StepPaidAt (A : ControlledPacketTests F b R ι) (mark next : ι → Bool → Fin m → Tag)
    (log : Bool → Fin m → LiftedFunction Tag (n + k)) (V : PacketAtlas Tag F n b)
    (trim : Bool) (d : ℕ) (H : RateThreshold m) (K : ℝ) (i : ι) (t : TransitionRequest m) (z : ℂ) : Prop :=
  ClearPoint (A.test i) t.sign t.band z →
    ((A.test i).geometry.room t.sign t.band).good z.re < signedHeight t.sign z →
    ForwardTarget A H i z → ∃ T : PrefixTruncation V.tree t.sign t.band t.prefixValues t.budget,
      (∀ a ∈ T.terms, a < max 0 t.budget + 1) ∧
      StepAt (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩) (fun a => V.raw t.sign (PacketLabel.child t.band t.prefixValues a))
        (log t.sign t.band) (keptTerms trim T.terms) (mark i t.sign t.band) (next i t.sign t.band) ((A.test i).input z) d
        (K * Real.exp (-t.budget * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re))

/-- The transitions at the selected point of each trial. -/
def StepsPaidAt (A : ControlledPacketTests F b R ι) (point : ι → ℂ) (owner : ι → Bool × Fin m) (mark next : ι → Bool → Fin m → Tag)
    (log : Bool → Fin m → LiftedFunction Tag (n + k)) (V : PacketAtlas Tag F n b)
    (trim : Bool) (Z : List (TransitionRequest m)) (d : ℕ) (H : RateThreshold m) (K : ℝ) : Prop :=
  ∀ i, ∀ t ∈ Z, owner i = (t.sign, t.band) → StepPaidAt A mark next log V trim d H K i t (point i)

theorem StepsPaid.at_points {mark next : ι → Bool → Fin m → Tag} {log : Bool → Fin m → LiftedFunction Tag (n + k)}
    {V : PacketAtlas Tag F n b} {trim : Bool} {Z : List (TransitionRequest m)} {d : ℕ} {H : RateThreshold m} {K : ℝ}
    (h : StepsPaid A mark next log V trim Z d H K) (point : ι → ℂ) (owner : ι → Bool × Fin m) :
    StepsPaidAt A point owner mark next log V trim Z d H K :=
  fun i t ht _ => h i t ht (point i)

theorem StepsPaidAt.mono {point : ι → ℂ} {owner : ι → Bool × Fin m} {mark next : ι → Bool → Fin m → Tag}
    {log : Bool → Fin m → LiftedFunction Tag (n + k)} {V : PacketAtlas Tag F n b}
    {trim : Bool} {Z Z' : List (TransitionRequest m)} {d d' : ℕ} {H H' : RateThreshold m} {K K' : ℝ}
    (h : StepsPaidAt A point owner mark next log V trim Z d H K) (sub : ∀ t ∈ Z', t ∈ Z) (le : d' ≤ d)
    (weaker : ∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u) (hK : K ≤ K') :
    StepsPaidAt A point owner mark next log V trim Z' d' H' K' := fun i t ht own clear high target => by
  obtain ⟨T, small, step⟩ := h i t (sub t ht) own clear high ⟨target.1, target.2.1, weaker i _ target.2.2⟩
  exact ⟨T, small, step.mono le (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)⟩


#print axioms StepsPaid.at_points
#print axioms StepsPaidAt.mono

end Hilbert16.CleanRoom.Series
