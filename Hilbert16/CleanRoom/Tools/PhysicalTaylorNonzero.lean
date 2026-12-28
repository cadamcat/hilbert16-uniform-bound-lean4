import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CoarseRegime
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.OrdinaryBox
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.BoundedExit
import Hilbert16.CleanRoom.Tools.PhysicalCurveDirections
import Hilbert16.CleanRoom.Tools.PhysicalTaylorJetRead
import Hilbert16.CleanRoom.Tools.PhysicalTaylorNormalization
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # A surviving polynomial derivative detects a nonzero scalar -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts Polynomial
open scoped Topology Polynomial

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}

/-- A zero slot has zero ordinary directional derivatives also
after division by any prescribed monomial, on a cofinal ordinary
neighborhood of the selected free inputs. -/
theorem Endpoint.zero_division_directional (E : Endpoint source) (i : Fin (E.d+1))
    (zero : (E.slots i).core.tree.array.IsZero) (γ : Space E.m) (z : Fin E.n) (q : ℕ) :
    ∀ᶠ a in atTop, ambientJet (List.replicate q (Fin.castAdd E.k z))
      (E.history.value (.mul (.base i) (.monomial (-γ)))) (E.anchors.point a) = 0 := by
  obtain ⟨r,hr,room⟩ := ordinary_box E.anchors (fun x => (E.slots i).value x=0)
    (fun W => Endpoint.zero_on_regime (J := E) (i := i) zero W)
  let f := E.history.value (.mul (.base i) (.monomial (-γ)))
  filter_upwards [room,E.anchors.ordinary_converges.eventually (ball_mem_nhds E.b hr)] with a ha near
  let dir : Space (E.n+E.k) := Pi.single (Fin.castAdd E.k z) 1
  let line (t : ℝ) := E.anchors.point a + t • dir
  have lineAn : AnalyticAt ℝ line 0 := by
    change AnalyticAt ℝ (fun t : ℝ => E.anchors.point a + ((ContinuousLinearMap.id ℝ ℝ).smulRight dir) t) 0
    exact analyticAt_const.add (ContinuousLinearMap.analyticAt _ _)
  let u := packetOrdinaryInput (n := E.n) (k := E.k)
  have cont : Continuous u := continuous_pi fun j => continuous_apply _
  have small : ∀ᶠ t in 𝓝 (0:ℝ), u (line t) ∈ ball E.b r := by
    apply ((cont.continuousAt).comp lineAn.continuousAt).tendsto.eventually
    apply isOpen_ball.mem_nhds
    have read : u (line 0) = u (E.anchors.point a) := by simp [line]
    change u (line 0) ∈ ball E.b r
    rwa [read]
  have zf : f ∘ line =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [small] with t ht
    have free : packetFreeInput (line t) = packetFreeInput (E.anchors.point a) := by
      funext j
      change E.anchors.point a (Fin.natAdd E.n j) + t * (dir (Fin.natAdd E.n j)) = _
      have ne : Fin.natAdd E.n j ≠ Fin.castAdd E.k z := by
        intro eq
        have val := congrArg Fin.val eq
        simp only [Fin.val_natAdd,Fin.val_castAdd] at val
        omega
      simp only [dir,Pi.single_eq_of_ne ne,mul_zero,add_zero]
      rfl
    have x : line t = Fin.append (u (line t)) (packetFreeInput (E.anchors.point a)) := by
      rw [← free]
      exact Fin.append_castAdd_natAdd.symm
    change E.history.value (.mul (.base i) (.monomial (-γ))) (line t) = 0
    have hx := E.chosen_division_value i γ (line t)
    rw [hx,x,ha (u (line t)) ht,zero_div]
  have an := E.chosen_division_analyticAt i γ _ (E.anchors.admissible a)
  change ambientJet (List.replicate q (Fin.castAdd E.k z)) f (E.anchors.point a) = 0
  rw [ambientJet_replicate an,← iteratedDeriv_directional f (E.anchors.point a) dir q an.contDiffAt]
  have jet := zf.iteratedDeriv_eq q
  exact jet.trans (by simp)

/-- If the finite jet is the differentiated polynomial of the
bounded transverse case, the transported stored scalar is nonzero
even when all its selected numerical samples vanish. -/
theorem not_zero_of_polynomial_jet_limits (E : Endpoint source) (i : Fin (E.d+1))
    (ν : Space E.m) (p : ℕ) (high : 1 < p) (z : Fin E.n)
    (top : ℝ) (nonzero : top ≠ 0) (γ : ℕ → ℝ) (survives : ∃ q < p-1, γ q ≠ 0) (u : ℝ)
    (limits : ∀ q < p, Tendsto (fun a =>
      ambientJet (List.replicate q (Fin.castAdd E.k z))
        (E.history.value (.mul (.base i) (.monomial (-ν)))) (E.anchors.point a))
        atTop (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u))) :
    ¬ (E.slots i).core.tree.array.IsZero := by
  intro zero
  let poly := VisibleCenter.polynomial p top top⁻¹ γ
  have polyNZ : poly ≠ 0 := by
    intro impossible
    have highest := congrArg (fun q : ℝ[X] => q.coeff p) impossible
    change (VisibleCenter.polynomial p top top⁻¹ γ).coeff p = 0 at highest
    rw [VisibleCenter.coefficient,if_neg (by omega),if_pos rfl,zero_add] at highest
    exact (div_ne_zero (mul_ne_zero nonzero (pow_ne_zero _ (inv_ne_zero nonzero)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) highest
  let q := poly.rootMultiplicity u
  have small : q < p := VisibleCenter.smaller_order p high top nonzero γ survives u
  have deriv : ((Polynomial.derivative^[q]) poly).eval u ≠ 0 := by
    rw [eval_iterate_derivative_rootMultiplicity,nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (eval_divByMonic_pow_rootMultiplicity_ne_zero _ polyNZ)
  have vanishing : Tendsto (fun a => ambientJet (List.replicate q (Fin.castAdd E.k z))
    (E.history.value (.mul (.base i) (.monomial (-ν)))) (E.anchors.point a)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (EventuallyEq.symm (E.zero_division_directional i zero ν z q))
  exact deriv (tendsto_nhds_unique (limits q small) vanishing)

#print axioms Endpoint.zero_division_directional
#print axioms not_zero_of_polynomial_jet_limits

end Hilbert16.CleanRoom
