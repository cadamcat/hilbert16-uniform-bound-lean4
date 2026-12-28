import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.BoundedFormulaPullback
import Hilbert16.CleanRoom.Tools.FormulaCoordinateRead
/-! # Admitting an actual formula in completed ordinary coordinates

The finite coordinate transport replaces old ordinary coordinates
and inverse differential columns by their actual formula readings.
Every analytic argument keeps its bound and limiting tuple under
the computed history map, so the resulting formula has the same
admission tests. Source: `04-calculus.tex:187–209,561–615`,
`05-elimination.tex:48–58,254–281,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {d n m k : ℕ} {a : ℕ → Space (n+k)} {b : Space n}
  {base : Fin d → Space (n+k) → ℝ} {scales : Space (n+k) → Space m}

/-- The selected directional formula inherits the operand admission. -/
theorem Admissible.inputDerivative {f : PacketFormula d n m k}
    (adm : f.Admissible a b base scales) (i : Fin (n+k)) :
    (inputDerivative i f).Admissible a b base scales := by
  induction i using Fin.addCases <;> simpa only [PacketFormula.inputDerivative,Fin.addCases_left,Fin.addCases_right,Admissible] using adm

/-- A finite sum of measured differential columns is admitted once
its coefficients and its operand are admitted. -/
theorem Admissible.inverseDirectional {f : PacketFormula d n m k}
    (adm : f.Admissible a b base scales) (coef : Fin (n+k) → PacketFormula d n m k)
    (paid : ∀ i, (coef i).Admissible a b base scales) :
    (inverseDirectional coef f).Admissible a b base scales := by
  have fold (l : List (PacketFormula d n m k)) : (∀ g ∈ l, g.Admissible a b base scales) →
      (l.foldr PacketFormula.add (.const 0)).Admissible a b base scales := by
    induction l with
    | nil => intro _; trivial
    | cons h t ih =>
      intro each
      exact ⟨each h (List.mem_cons_self),ih (fun g hg => each g (List.mem_cons_of_mem _ hg))⟩
  apply fold
  intro g hg
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
  exact ⟨paid i,adm.inputDerivative i⟩

variable {T U V : Type} {m₀ n₀ k₀ N N' K K' M D D' : ℕ}
  {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {G : FlagSignature M K} {G' : FlagSignature M K'} {c : Space N} {c' : Space N'}
  {Y : Fin (D+1) → RealPacketField U G N c} {Z : Fin (D'+1) → RealPacketField V G' N' c'}
  {B : PacketRegimeWitness (Y 0).core} {B' : PacketRegimeWitness (Z 0).core}
  (H : StageHistory source Y B) (H' : StageHistory source Z B') (h : H.endpoint.Earlier H'.endpoint)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Formula transport with actual coordinate and inverse-column
readings preserves all nested analytic admission tests. -/
theorem admissible_through_history (calculus : Packages.FormulaPacketClosure source)
    (base : Fin (D+1) → PacketFormula (D'+1) N' M K')
    (ord : Fin N → PacketFormula (D'+1) N' M K')
    (inv : Fin (N+K) → Fin (N'+K') → PacketFormula (D'+1) N' M K')
    (baseAdm : ∀ i, Stage.wellFormed Z B' (base i)) (ordAdm : ∀ j, Stage.wellFormed Z B' (ord j))
    (invAdm : ∀ i j, Stage.wellFormed Z B' (inv i j))
    (bases : ∀ i x, x ∈ (Z 0).core.realDomain → H'.value (base i) x = (Y i).value (H.endpoint.inputAt H'.endpoint h x))
    (ordinary : ∀ i x, x ∈ (Z 0).core.realDomain → H'.value (ord i) x =
      H.endpoint.inputAt H'.endpoint h x (Fin.castAdd K i))
    (inverse : ∀ i x, x ∈ (Z 0).core.realDomain →
      fderiv ℝ (H.endpoint.inputAt H'.endpoint h) x (fun j => H'.value (inv i j) x) = Pi.single i 1)
    (f : PacketFormula (D+1) N M K) (adm : Stage.wellFormed Y B f)
    (nodes : differentiableNodes (fun i => (Y i).value) (Y 0).scale
      ((H.endpoint.inputAt H'.endpoint h) '' (Z 0).core.realDomain) f) :
    Stage.wellFormed Z B' (through base ord inv f) := by
  let φ := H.endpoint.inputAt H'.endpoint h
  have scale : ∀ x ∈ (Z 0).core.realDomain, (Z 0).scale x = (Y 0).scale (φ x) := by
    intro x hx
    obtain ⟨eq,read⟩ := h.current
    funext j
    have readj := read x hx j
    change (Y 0).scale (φ x) (Fin.cast eq j) = (Z 0).scale x j at readj
    have cast : Fin.cast eq j = j := by cases eq; rfl
    rw [cast] at readj
    exact readj.symm
  have exactRead (g : PacketFormula (D+1) N M K)
      (good : differentiableNodes (fun i => (Y i).value) (Y 0).scale (φ '' (Z 0).core.realDomain) g) :
      EqOn (H'.value (through base ord inv g)) (H.value g ∘ φ) (Z 0).core.realDomain :=
    eval_through base ord inv _ _ _ _ φ _ (Z 0).core.realDomain_open
      (fun x hx => (h.analytic_input _ hx).differentiableAt) bases ordinary scale inverse g good
  induction f with
  | base i => exact baseAdm i
  | ordinary j => exact ordAdm j
  | const _ | monomial _ => trivial
  | add f g hf hg => exact ⟨hf adm.1 nodes.1,hg adm.2 nodes.2⟩
  | mul f g hf hg => exact ⟨hf adm.1 nodes.1,hg adm.2 nodes.2⟩
  | deriv i f ih => exact (ih adm nodes.1).inverseDirectional (inv (Fin.castAdd K i)) (invAdm _)
  | freeDeriv i f ih => exact (ih adm nodes.1).inverseDirectional (inv (Fin.natAdd N i)) (invAdm _)
  | analytic s G U fs ih =>
    obtain ⟨op,analytic,real,each,bounded,z,inU,lim⟩ := adm
    have transfer (i : Fin s) :
        PacketFormula.BoundedNear B'.point c' (H'.value (through base ord inv (fs i))) ∧
          Tendsto (fun a => (H'.value (through base ord inv (fs i)) (B'.point a) : ℂ)) atTop (𝓝 (z i)) := by
      have complex := tendsto_pi_nhds.mp lim i
      have realLim : Tendsto (H.value (fs i) ∘ B.point) atTop (𝓝 (z i).re) :=
        Complex.continuous_re.continuousAt.tendsto.comp complex
      have eq := tendsto_nhds_unique (Complex.continuous_ofReal.continuousAt.tendsto.comp realLim) complex
      obtain ⟨bound,conv⟩ := h.bounded_formula_pullback calculus (fs i) (each i) (bounded i) realLim
        (H'.value (through base ord inv (fs i))) (exactRead (fs i) (nodes i))
      refine ⟨bound,?_⟩
      rw [← eq]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp conv
    exact ⟨op,analytic,real,fun i => ih i (each i) (nodes i), fun i => (transfer i).1,
      z,inU,tendsto_pi_nhds.mpr fun i => (transfer i).2⟩

#print axioms Admissible.inverseDirectional
#print axioms admissible_through_history

end Hilbert16.CleanRoom.PacketFormula
