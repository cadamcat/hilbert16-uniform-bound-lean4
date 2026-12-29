import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteAlignedFormation
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
/-! # Serving finite formula evaluations with scheduled answers -/

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open private atOwnPower restrict_atPower_twice from Hilbert16.CleanRoom.Calculus.PreparedRouteAlignedFormation

variable {T Tag : Type} {m₀ k₀ n₀ m n k d s : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The scheduled law serves the actual evaluated list on the restricted
chart at its selected power and original coherence order.
Source: `04-calculus.tex:197–241,623–652,663–694,1068–1087`. -/
structure ScheduledPreparedEvaluationCut
    (V : ServedChart (Y 0).core) (order : ℕ) (fs : Fin s → PacketFormula (d + 1) n m k)
    (B : PacketRegimeWitness (Y 0).core) where
  evaluation : ScheduledPreparedEvaluation Y B fs
  power : ℝ
  lower : 2 < power
  upper : power ≤ (V.restrict evaluation.context).power
  near : ℕ → Set (ComplexSpace n)
  served : ScheduledPreparedListedOn ((V.restrict evaluation.context).atPower power lower upper)
    near order (fun i => (evaluation.fields i).core)

/-- A stored chart serves every requested finite formula evaluation
through its actual scheduled chart restriction.
Source: `04-calculus.tex:197–241,663–694,1068–1087`. -/
structure ScheduledPreparedEvaluationService
    (Y : Fin (d + 1) → RealPacketField Tag F n b) (B : PacketRegimeWitness (Y 0).core) where
  ready : ScheduledPreparedRawReady Y
  chart : ServedChart (Y 0).core
  near : ℕ → Set (ComplexSpace n)
  order : ℕ
  stored : ScheduledPreparedListedOn chart near order (fun i => (Y i).core)
  evaluate : ∀ s (fs : Fin s → PacketFormula (d + 1) n m k),
    (∀ i, Stage.wellFormed Y B (fs i)) → ScheduledPreparedEvaluationCut (Y := Y) chart order fs B

private theorem scheduled_listed_congr {l v : ℕ} {c : Space l}
    {C D : PacketCore Tag F l c} {V : ServedChart C} {U : ServedChart D}
    {near : ℕ → Set (ComplexSpace l)} {order : ℕ} {X X' : Fin v → PacketCore Tag F l c}
    (same : C = D) (chart : HEq V U) (members : X = X') (listed : ScheduledPreparedListedOn V near order X) :
    ScheduledPreparedListedOn U near order X' := by
  subst members same
  cases chart
  exact listed

end Hilbert16.CleanRoom.Route
