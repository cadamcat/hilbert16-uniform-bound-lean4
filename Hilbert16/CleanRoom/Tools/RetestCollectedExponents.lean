import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.FlagSequences.ExponentTransport
/-! # Collected exponents on the retained flag

Arithmetic collection and the stored monomial names are preserved
by the exact zero extension in a retest. Source:
`04-calculus.tex:1121–1133`, `05-elimination.tex:264–289`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {d n m k D N M K : ℕ}
  (s : Fin d → Fin D) (o : Fin n → Fin N) (u : Fin k → Fin K) (q : Fin m ↪o Fin M)

private theorem transport_zero : extendScaleCoefficient q 0 = 0 := by
  funext j
  simp [extendScaleCoefficient]

private theorem transport_add (a b : Space m) :
    extendScaleCoefficient q (a+b) = extendScaleCoefficient q a + extendScaleCoefficient q b := by
  funext j
  by_cases retained : j ∈ range q
  · obtain ⟨i,rfl⟩ := retained
    simp
  · simp [extendScaleCoefficient_new _ _ _ retained]

/-- The selected stored monomial has the raised coefficient vector. -/
theorem pureExponent_retest (f : PacketFormula d n m k) {a : ℕ → Option (Space m)}
    {b : ℕ → Option (Space M)} (same : ∀ i, b (s i).val = (a i.val).map (extendScaleCoefficient q)) :
    (f.map s o u (extendScaleCoefficient q)).pureExponent b =
      (f.pureExponent a).map (extendScaleCoefficient q) := by
  induction f with
  | base i => exact same i
  | mul f g ih jh =>
    simp only [map,pureExponent,ih,jh]
    cases f.pureExponent a <;> cases g.pureExponent a <;> simp [transport_add]
  | _ => rfl

/-- In a retest, exposing an actual earlier monomial name commutes
with raising the formula to the retained flag. -/
theorem expose_retest (f : PacketFormula d n m k) {a : ℕ → Option (Space m)}
    {b : ℕ → Option (Space M)} (same : ∀ i, b (s i).val = (a i.val).map (extendScaleCoefficient q)) :
    (f.map s o u (extendScaleCoefficient q)).expose b =
      (f.expose a).map s o u (extendScaleCoefficient q) := by
  induction f with
  | base i =>
    simp only [map,expose,same]
    cases a i.val <;> rfl
  | add _ _ h g | mul _ _ h g => simp only [map,expose,h,g]
  | deriv _ _ h | freeDeriv _ _ h => simp only [map,expose,h]
  | analytic _ _ _ _ h => simp only [map,expose,h]
  | _ => rfl

private def raiseTerm (a : ProductTerm d n m k) : ProductTerm D N M K :=
  (extendScaleCoefficient q a.1, a.2.map (PacketFormula.map s o u (extendScaleCoefficient q)))

private theorem raise_joinTerm (a b : ProductTerm d n m k) :
    raiseTerm s o u q (joinTerm a b) = joinTerm (raiseTerm s o u q a) (raiseTerm s o u q b) := by
  simp only [raiseTerm,joinTerm,transport_add,List.map_append]

private theorem products_retest (f : PacketFormula d n m k) :
    (f.map s o u (extendScaleCoefficient q)).products = f.products.map (raiseTerm s o u q) := by
  induction f with
  | add f g hf hg => simp only [map,products,hf,hg,List.map_append]
  | mul f g hf hg =>
    simp only [map,products,hf,hg,List.flatMap_map,List.map_flatMap,List.map_map]
    apply congrArg (List.flatMap · f.products)
    funext a
    apply congrArg (List.map · g.products)
    funext b
    exact (raise_joinTerm s o u q a b).symm
  | monomial => rfl
  | _ => simp only [map,products,List.map_cons,List.map_nil,raiseTerm,transport_zero]

private theorem exponentHeads_retest (f : PacketFormula d n m k) :
    (f.map s o u (extendScaleCoefficient q)).products.map Prod.fst =
      (f.products.map Prod.fst).map (extendScaleCoefficient q) := by
  rw [products_retest,List.map_map,List.map_map]
  rfl

private theorem innerExponents_retest (f : PacketFormula d n m k) :
    (f.map s o u (extendScaleCoefficient q)).innerExponents =
      f.innerExponents.map (extendScaleCoefficient q) := by
  induction f with
  | add f g hf hg | mul f g hf hg => simp only [map,innerExponents,hf,hg,List.map_append]
  | deriv i f hf | freeDeriv i f hf =>
    simp only [map,innerExponents,hf,exponentHeads_retest,List.map_append]
  | analytic n G O fs ih =>
    simp only [map,innerExponents,ih,exponentHeads_retest,List.map_flatten,List.map_ofFn]
    apply congrArg (fun a : Fin n → List (Space M) => (List.ofFn a).flatten)
    funext i
    exact (List.map_append ..).symm
  | _ => rfl

/-- The gathered exponents, including the independent derivative
and analytic argument boundaries, retain precisely their old order. -/
theorem exponents_retest (f : PacketFormula d n m k) :
    (f.map s o u (extendScaleCoefficient q)).exponents = f.exponents.map (extendScaleCoefficient q) := by
  simp only [exponents,exponentHeads_retest,innerExponents_retest,List.map_append]

#print axioms pureExponent_retest
#print axioms expose_retest
#print axioms exponents_retest

end Hilbert16.CleanRoom.PacketFormula
