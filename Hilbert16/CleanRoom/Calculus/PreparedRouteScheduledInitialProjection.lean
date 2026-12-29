import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
/-! # Evaluation of the initial chart on common ordinary neighborhoods -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D I : ScheduledPreparedEndpoint source} {l : ℕ}

/-- The whole scale tuple and passive block at a single point of
the initial chart. Keep the actual map so that analytic germ
comparisons there can be pulled back to the independent variables.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,387–400`. -/
structure InitialProjection (D I : ScheduledPreparedEndpoint source) (l : ℕ) where
  input : Space (D.n + D.k) → Space (I.n + I.k)
  index : ℕ → ℕ
  strict : StrictMono index
  analytic : AnalyticOnNhd ℝ input D.field.core.realDomain
  inside : MapsTo input D.field.core.realDomain I.field.core.realDomain
  sends : D.SendsBalls I input index
  scale : ∀ x ∈ D.field.core.realDomain, ∀ (i : Fin D.m) (j : Fin I.m), i.val = j.val →
    D.field.scale x i = I.field.scale (input x) j
  passive : ∀ x (i : Fin D.n) (j : Fin I.n), i.val = j.val → i.val < l →
    x (Fin.castAdd D.k i) = input x (Fin.castAdd I.k j)

namespace InitialProjection

def start (E : ScheduledPreparedEndpoint source) (l : ℕ) : E.InitialProjection E l :=
  ⟨id, id, strictMono_id, fun _ _ => analyticAt_id, fun _ h => h,
    fun r hr => ⟨r, hr, Eventually.of_forall fun _ _ h => h⟩,
    fun _ _ _ _ eq => by cases Fin.ext eq; rfl,
    fun _ _ _ eq _ => by cases Fin.ext eq; rfl⟩

theorem append (previous : Nonempty (E.InitialProjection I l))
    (uncut : D.NoCut) (action : Instruction)
    (f : Space (D.n + D.k) → Space (E.n + E.k)) (s : ℕ → ℕ) (hs : StrictMono s)
    (last : D.path = ScheduledPreparedPosition.append E E.path action f s hs)
    (adm : MapsTo f D.field.core.realDomain E.field.core.realDomain)
    (nodes : ∀ x ∈ D.field.core.realDomain, ∀ (i : Fin D.m), ∃ j : Fin E.m,
      i.val = j.val ∧ D.field.scale x i = E.field.scale (f x) j)
    (ord : ∀ x (i : Fin D.n), i.val < l →
      ∃ j : Fin E.n, i.val = j.val ∧ x (Fin.castAdd D.k i) = f x (Fin.castAdd E.k j)) :
    Nonempty (D.InitialProjection I l) := by
  obtain ⟨prior⟩ := previous
  let pos : ScheduledPreparedPosition source (D.n + D.k) := ⟨E, action, f, s, hs⟩
  have mem : pos ∈ D.path := by
    rw [last]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have room : D.SendsBalls E f s := D.chain.suffix_balls uncut pos mem
  refine ⟨⟨prior.input ∘ f, prior.index ∘ s, prior.strict.comp hs, ?_, prior.inside.comp adm,
    prior.sends.comp room hs, ?_, ?_⟩⟩
  · intro x hx
    exact (prior.analytic _ (adm hx)).comp (D.position_analytic mem _ hx)
  · intro x hx i j eq
    obtain ⟨u, same, scales⟩ := nodes x hx i
    exact scales.trans (prior.scale _ (adm hx) u j (same.symm.trans eq))
  · intro x i j eq small
    obtain ⟨u, same, coords⟩ := ord x i small
    exact coords.trans (prior.passive _ u j (same.symm.trans eq) (same ▸ small))

end InitialProjection
end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
