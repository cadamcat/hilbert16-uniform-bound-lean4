import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RegimeTransfer
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.PromotionPassiveFibers
import Hilbert16.CleanRoom.Tools.RestrictionFreeMoves
import Hilbert16.FlagSequences.ExponentTransport
/-! # Fiber-constant formulas and actual pullbacks

The raised scalar formula uses only the retained ordinary
coordinates and scales. A later actual chart can read the same
fiber constancy along its pulled-back regimes.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

/-- A raised formula uses only the retained coordinates and the
fiber-constant retained scale and slot functions. -/
theorem FibersOn.raised {U : Set (Space (D.n+D.k))} (h : p.FibersOn U) (op : IsOpen U)
    (f : PacketFormula (E.d+1) E.n E.m E.k) : FiberConstant p.selector U (D.history.value (p.raise f)) := by
  induction f with
  | base i => exact h.1 i
  | ordinary j =>
    intro x hx y hy pair
    have read := congrFun pair (Fin.castAdd E.k j)
    rw [p.selector_apply,p.selector_apply] at read
    change x (Fin.castAdd D.k (p.ordinary j)) = y (Fin.castAdd D.k (p.ordinary j))
    simpa only [Retention.project,Fin.append_left] using read
  | const _ => exact fun _ _ _ _ _ => rfl
  | monomial c =>
    intro x hx y hy pair
    change Real.exp (-(∑ j, extendScaleCoefficient p.node c j * D.field.scale x j)) =
      Real.exp (-(∑ j, extendScaleCoefficient p.node c j * D.field.scale y j))
    rw [extendScaleCoefficient_sum,extendScaleCoefficient_sum]
    apply congrArg (fun z : ℝ => Real.exp (-z))
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (c j * ·) (h.2 j x hx y hy pair)
  | add f g hf hg =>
    intro x hx y hy pair
    exact congrArg₂ (· + ·) (hf x hx y hy pair) (hg x hx y hy pair)
  | mul f g hf hg =>
    intro x hx y hy pair
    exact congrArg₂ (· * ·) (hf x hx y hy pair) (hg x hx y hy pair)
  | deriv i _ ih => exact ih.derivative op (Pi.single (Fin.castAdd D.k (p.ordinary i)) 1)
  | freeDeriv i _ ih => exact ih.derivative op (Pi.single (Fin.natAdd D.n (p.free i)) 1)
  | analytic s G U args ih =>
    intro x hx y hy pair
    simp only [StageHistory.value,Retention.raise,PacketFormula.map,PacketFormula.eval]
    refine congrArg Complex.re (congrArg G (funext fun i => ?_))
    exact congrArg Complex.ofReal (ih i x hx y hy pair)

/-- A local fiber receipt applies to a sequence if every
subsequence has a further actual admitted regime. -/
theorem LocalFibers.on_sequence {p : Retention E D} (h : p.LocalFibers) (x : ℕ → Space (D.n+D.k))
    (regime : ∀ s : ℕ → ℕ, StrictMono s → ∃ t : ℕ → ℕ, StrictMono t ∧
      RegimeAt D.field.core (x ∘ s ∘ t)) :
    ∀ᶠ a in atTop, ∃ U : Set (Space (D.n+D.k)),
      IsOpen U ∧ x a ∈ U ∧ U ⊆ D.field.core.realDomain ∧ p.FibersOn U := by
  apply eventually_of_subseq
  intro s hs
  obtain ⟨t,ht,W,eq⟩ := regime s hs
  refine ⟨t,?_⟩
  have v := h W
  rw [eq] at v
  exact v

/-- Pull a local fiber receipt back along an actual map that
keeps the free inputs and approaches the original ordinary base. -/
theorem LocalFibers.pullback {p : Retention E D} (h : p.LocalFibers)
    {Tag : Type} {l : ℕ} {c : Space l} {K : PacketCore Tag D.F l c}
    (f : Space (l+D.k) → Space (D.n+D.k))
    (inside : ∀ x ∈ K.realDomain, f x ∈ D.field.core.realDomain)
    (free : ∀ x j, f x (Fin.natAdd D.n j) = x (Fin.natAdd l j))
    (ord : ∀ W : PacketRegimeWitness K, ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun a j => f (W.point (s a)) (Fin.castAdd D.k j)) atTop (𝓝 D.b))
    (W : PacketRegimeWitness K) :
    ∀ᶠ a in atTop, ∃ U : Set (Space (D.n+D.k)), IsOpen U ∧ f (W.point a) ∈ U ∧
      U ⊆ D.field.core.realDomain ∧ p.FibersOn U := by
  apply h.on_sequence (f ∘ W.point)
  intro s hs
  obtain ⟨t,ht,lim⟩ := ord (reindex W s hs)
  obtain ⟨u,hu,regime⟩ := regimeAt_of_free (reindex (reindex W s hs) t ht) D.field.core
    (fun a => f (W.point (s (t a)))) (fun a => inside _ (W.admissible _)) lim (fun a j => free _ j)
  exact ⟨t ∘ u,ht.comp hu,regime⟩

end Retention

#print axioms Retention.FibersOn.raised
#print axioms Retention.LocalFibers.pullback

end Hilbert16.CleanRoom
