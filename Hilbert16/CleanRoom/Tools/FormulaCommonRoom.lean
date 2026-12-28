import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RetainedCoordinates
/-! # Formula admissibility on two actual fields with common inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {d n m k : ℕ} {base base' : Fin d → Space (n+k) → ℝ}
  {scale scale' : Space (n+k) → Space m}

/-- Equal germs of the slots and scale coordinates give equal germs
of the literal formula, including both independent derivatives. -/
theorem eval_congr_germ {x : Space (n+k)}
    (common : ∀ᶠ y in 𝓝 x, (∀ i, base i y = base' i y) ∧ scale y = scale' y)
    (f : PacketFormula d n m k) : f.eval base scale =ᶠ[𝓝 x] f.eval base' scale' := by
  induction f with
  | base i => exact common.mono fun _ h => h.1 i
  | ordinary | const => exact EventuallyEq.rfl
  | monomial γ =>
    filter_upwards [common] with y hy
    change Real.exp (-(∑ i, γ i * scale y i)) = Real.exp (-(∑ i, γ i * scale' y i))
    rw [hy.2]
  | add f g hf hg =>
    filter_upwards [hf,hg] with y a b
    exact congrArg₂ (· + ·) a b
  | mul f g hf hg =>
    filter_upwards [hf,hg] with y a b
    exact congrArg₂ (· * ·) a b
  | deriv i f hf | freeDeriv i f hf =>
    filter_upwards [hf.eventually_nhds] with y hy
    have eq : f.eval base scale =ᶠ[𝓝 y] f.eval base' scale' := hy
    simp only [eval,eq.fderiv_eq]
  | analytic s G U fs ih =>
    filter_upwards [eventually_all.mpr ih] with y hy
    exact congrArg (fun v : ComplexSpace s => (G v).re) (funext fun i => congrArg Complex.ofReal (hy i))

variable {a a' : ℕ → Space (n+k)} {b : Space n} {s : ℕ → ℕ}

/-- A bound on a genuine ordinary ball is inherited by the literal
formula on the selected common ball of independent inputs. -/
theorem BoundedNear.on_common_room (hs : StrictMono s) (points : a' = a ∘ s)
    (common : ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in atTop, ∀ t ∈ Metric.ball b r,
      ∀ᶠ y in 𝓝 (Fin.append t (fun j => a' q (Fin.natAdd n j))),
        (∀ i, base i y = base' i y) ∧ scale y = scale' y)
    (g : PacketFormula d n m k) (h : BoundedNear a b (g.eval base scale)) :
    BoundedNear a' b (g.eval base' scale') := by
  obtain ⟨r,hr,room⟩ := common
  obtain ⟨ρ,M,hρ,hM,bd⟩ := h
  refine ⟨min ρ r,M,lt_min hρ hr,hM,?_⟩
  filter_upwards [hs.tendsto_atTop.eventually bd,room] with q hq same t ht
  have near := lt_min_iff.mp (Metric.mem_ball.mp ht)
  have eq := (eval_congr_germ (same t (Metric.mem_ball.mpr near.2)) g).self_of_nhds
  rw [← eq,points]
  exact hq t (Metric.mem_ball.mpr near.1)

set_option maxHeartbeats 6000000 in
/-- A common ordinary ball along the actual selected anchors pays
both the genuine ordinary bounds and the limiting analytic argument
for every already admitted expression. The two field objects need
not be the same calculation. -/
theorem admissible_of_common_room (hs : StrictMono s) (points : a' = a ∘ s)
    (ordinary : Tendsto (fun q j => a' q (Fin.castAdd k j)) atTop (𝓝 b))
    (common : ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in atTop, ∀ t ∈ Metric.ball b r,
      ∀ᶠ y in 𝓝 (Fin.append t (fun j => a' q (Fin.natAdd n j))),
        (∀ i, base i y = base' i y) ∧ scale y = scale' y)
    (f : PacketFormula d n m k) (old : Admissible a b base scale f) :
    Admissible a' b base' scale' f := by
  obtain ⟨r,hr,room⟩ := common
  have anchors (g : PacketFormula d n m k) : ∀ᶠ q in atTop,
      g.eval base' scale' (a' q) = g.eval base scale (a (s q)) := by
    filter_upwards [room,ordinary.eventually (Metric.ball_mem_nhds b hr)] with q same near
    have eq := (eval_congr_germ (same _ near) g).self_of_nhds
    have join : Fin.append (fun j : Fin n => a' q (Fin.castAdd k j))
        (fun j : Fin k => a' q (Fin.natAdd n j)) = a' q := Fin.append_castAdd_natAdd
    rw [join] at eq
    rw [← eq,points]
    rfl
  induction f with
  | base | ordinary | const | monomial => trivial
  | add f g hf hg | mul f g hf hg => exact ⟨hf old.1,hg old.2⟩
  | deriv j f hf | freeDeriv j f hf => exact hf old
  | analytic l G U fs ih =>
    obtain ⟨op,an,real,adm,bd,z,hz,lim⟩ := old
    refine ⟨op,an,real,fun i => ih i (adm i),fun i => BoundedNear.on_common_room hs points ⟨r,hr,room⟩ (fs i) (bd i),z,hz,?_⟩
    refine (lim.comp hs.tendsto_atTop).congr' ?_
    filter_upwards [eventually_all.mpr (fun i => anchors (fs i))] with q hq
    funext j
    exact congrArg Complex.ofReal (hq j).symm

#print axioms eval_congr_germ
#print axioms BoundedNear.on_common_room
#print axioms admissible_of_common_room

end Hilbert16.CleanRoom.PacketFormula
