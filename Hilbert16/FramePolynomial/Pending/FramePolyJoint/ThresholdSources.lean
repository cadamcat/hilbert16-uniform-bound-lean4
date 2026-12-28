import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CompleteSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.InheritedSources
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawSources
/-!
# Source provenance under stronger numerical thresholds

Source: 03-separation.tex:174–205; 04-calculus.tex:407–452.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}
  {A : PacketTuple C s} {p : PacketPolynomial s}
  {Rin Rout : PacketRequest m n k b} {ι : Type}
  {Tin : ControlledPacketTests F b Rin ι} {Tout : ControlledPacketTests F b Rout ι}
  {Ectx : ∀ i, PacketEvaluation C (Tin.test i)}
  {Ein : ∀ e i, PacketEvaluation (A.core e) (Tin.test i)}
  {Bctx : DifferentiatedPacketBounds Tin Ectx}
  {Bin : ∀ e, DifferentiatedPacketBounds Tin (Ein e)}
  {Eout : ∀ i, PacketEvaluation (framePolyCore A p) (Tout.test i)}
  {H H' : RateThreshold m} {lam c : ℝ}

/-- A product source retains its factor and original input index at a stronger threshold. -/
def FrameProductSourceTerm.strengthen {i : ι} {sign : Bool} {j : Fin m}
    (hready : ∀ x, H'.Ready (Tout.test i).path x → H.Ready (Tout.test i).path x)
    (t : FrameProductSourceTerm A p Bin Eout i sign j H lam c) :
    FrameProductSourceTerm A p Bin Eout i sign j H' lam c :=
  { t with
    term := strengthenSource hready t.term
    active_origin := fun z hz hr hv => t.active_origin z hz (hready _ hr) hv }

/-- An inherited source retains its context index and exact data at a stronger threshold. -/
def FrameInheritedSourceTerm.strengthen {i : ι} {sign : Bool} {j : Fin m}
    (hready : ∀ x, H'.Ready (Tout.test i).path x → H.Ready (Tout.test i).path x)
    (t : FrameInheritedSourceTerm A p Bctx Eout i sign j H) :
    FrameInheritedSourceTerm A p Bctx Eout i sign j H' :=
  { t with
    term := strengthenSource hready t.term
    active_origin := fun z hz hr hv => t.active_origin z hz (hready _ hr) hv }

/-- Strengthen every decomposition and its actual product or inherited provenance together. -/
def FrameSourceContract.strengthen
    (hready : ∀ i x, H'.Ready (Tout.test i).path x → H.Ready (Tout.test i).path x)
    (D : FrameSourceContract A p Bctx Bin Eout H lam c) :
    FrameSourceContract A p Bctx Bin Eout H' lam c where
  sourceCount := D.sourceCount
  sourcePrecision := D.sourcePrecision
  sourcePrecision_positive := D.sourcePrecision_positive
  prefactorBound := D.prefactorBound
  prefactorBound_positive := D.prefactorBound_positive
  sources := fun i sign j a ha word hw direction =>
    strengthenDecomposition (hready i) (D.sources i sign j a ha word hw direction)
  origin := by
    intro i sign j a ha word hw direction q
    rcases D.origin i sign j a ha word hw direction q with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine Or.inl ⟨t.strengthen (hready i), ?_⟩
      change strengthenSource (hready i) t.term =
        strengthenSource (hready i) ((D.sources i sign j a ha word hw direction).source q)
      rw [ht]
    · refine Or.inr ⟨t.strengthen (hready i), ?_⟩
      change strengthenSource (hready i) t.term =
        strengthenSource (hready i) ((D.sources i sign j a ha word hw direction).source q)
      rw [ht]
  source_count := D.source_count
  source_precision := D.source_precision
  source_prefactor := D.source_prefactor
  source_cost_lower := D.source_cost_lower

/-- Strengthening retains the uniform constants and every numerical source datum exactly. -/
theorem FrameSourceContract.strengthen_data
    (hready : ∀ i x, H'.Ready (Tout.test i).path x → H.Ready (Tout.test i).path x)
    (D : FrameSourceContract A p Bctx Bin Eout H lam c) :
    (D.strengthen hready).sourceCount = D.sourceCount ∧
    (D.strengthen hready).sourcePrecision = D.sourcePrecision ∧
    (D.strengthen hready).prefactorBound = D.prefactorBound ∧
    ∀ i sign j a ha word hw direction,
      ((D.strengthen hready).sources i sign j a ha word hw direction).count =
        (D.sources i sign j a ha word hw direction).count ∧
      ∀ q,
        let t := ((D.strengthen hready).sources i sign j a ha word hw direction).source q
        let t₀ := (D.sources i sign j a ha word hw direction).source q
        t.mechanism = t₀.mechanism ∧ t.value = t₀.value ∧ t.cost = t₀.cost ∧
        t.costLower = t₀.costLower ∧ t.precision = t₀.precision ∧ t.prefactor = t₀.prefactor := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intros
  exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The same weight and reserve pay the same actual precisions after strengthening. -/
theorem FrameSourceContract.strengthen_join_room
    (hready : ∀ i x, H'.Ready (Tout.test i).path x → H.Ready (Tout.test i).path x)
    (D : FrameSourceContract A p Bctx Bin Eout H lam c) (w reserve : ℝ)
    (hroom : ∀ i sign j a ha word hw direction q j₀,
      ((D.sources i sign j a ha word hw direction).source q).mechanism.joinIndex = some j₀ →
      w * (Tout.test i).geometry.constant * (Tout.test i).geometry.epsilon j₀ ≤
        reserve * (((D.sources i sign j a ha word hw direction).source q).precision *
          ((D.sources i sign j a ha word hw direction).source q).costLower)) :
    ∀ i sign j a ha word hw direction q j₀,
      (((D.strengthen hready).sources i sign j a ha word hw direction).source q).mechanism.joinIndex =
        some j₀ →
      w * (Tout.test i).geometry.constant * (Tout.test i).geometry.epsilon j₀ ≤
        reserve * ((((D.strengthen hready).sources i sign j a ha word hw direction).source q).precision *
          (((D.strengthen hready).sources i sign j a ha word hw direction).source q).costLower) :=
  hroom

end Hilbert16.FramePolynomial
