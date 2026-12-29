import Hilbert16.CleanRoom.Calculus.WideFrame
/-! # Safe columns read on the real input

The poles of the first raw functions lie at real phases. A column avoids them because of its own real
input, whatever continuation reads the raws above that column. The joint law of a packet list keeps only
the existence of such columns for each holomorphic ordinary test. After an ordinary implicit solution the
solved coordinates change from band to band, and no holomorphic test follows them at all heights, so the
columns of the solved chart have to be found on its real branch. This law records what is read there: for
each choice of determinations a set of real inputs, met by every slow real curve over the free paths with these
determinations, above which the raws of a finite request have no exceptional growth.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127,1077–1087`; `08-mixed.tex:579–644,1285–1297`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Good windows for smaller good sets are good windows for larger ones. -/
theorem GoodWindows.mono {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {T : PacketTest F n₁ b₁ R₁}
    {Cw : ℝ} {times : Set ℝ} {input : ℝ → Space (n + k)} {Good Good' : Option (Fin m) → Set (Space (n + k))} {u : ℝ}
    (h : GoodWindows T Cw times input Good' u) (sub : ∀ o, Good' o ⊆ Good o) : GoodWindows T Cw times input Good u :=
  ⟨sub none h.column, fun j hj active v hv w => sub (some j) (h.window j hj active v hv w)⟩

/-- Good windows on more times are good windows on fewer. -/
theorem GoodWindows.times_mono {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {T : PacketTest F n₁ b₁ R₁}
    {Cw : ℝ} {times times' : Set ℝ} {input : ℝ → Space (n + k)} {Good : Option (Fin m) → Set (Space (n + k))} {u : ℝ}
    (h : GoodWindows T Cw times input Good u) (sub : times' ⊆ times) : GoodWindows T Cw times' input Good u :=
  ⟨h.column, fun j hj active v hv w => h.window j hj active v (sub hv) w⟩

end Hilbert16.CleanRoom
