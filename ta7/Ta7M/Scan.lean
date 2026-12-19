import Mathlib.Data.List.Basic
/-!
# Accumulating loops without intermediate lists, with membership lemmas
-/
namespace Ta7N

/-- `scan g step a k acc` runs `acc ← g x acc` for `x = a, a + step, …` (`k` values). -/
@[specialize] def scan {β : Type} (g : ℕ → List β → List β) (step : ℕ) : ℕ → ℕ → List β → List β
  | _, 0, acc => acc
  | a, k + 1, acc => scan g step (a + step) k (g a acc)

section
variable {β : Type} (g : ℕ → List β → List β) (step : ℕ)

lemma scan_mono (hg : ∀ a acc x, x ∈ acc → x ∈ g a acc) :
    ∀ k a acc x, x ∈ acc → x ∈ scan g step a k acc
  | 0, _, _, _, h => h
  | k + 1, a, acc, x, h => scan_mono hg k (a + step) (g a acc) x (hg a acc x h)

lemma scan_mem (hg : ∀ a acc x, x ∈ acc → x ∈ g a acc) :
    ∀ k a acc x i, i < k → (∀ acc', x ∈ g (a + step * i) acc') → x ∈ scan g step a k acc
  | 0, _, _, _, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | k + 1, a, acc, x, i, hi, hx => by
    unfold scan
    rcases i with _ | i
    · exact scan_mono g step hg k _ _ x (by simpa using hx (acc))
    · apply scan_mem hg k (a + step) (g a acc) x i (by omega)
      intro acc'
      have := hx acc'
      rwa [Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm] at this

lemma scan_sound (Q : β → Prop) (hg : ∀ a acc x, x ∈ g a acc → x ∈ acc ∨ Q x) :
    ∀ k a acc x, x ∈ scan g step a k acc → x ∈ acc ∨ Q x
  | 0, _, _, _, h => Or.inl h
  | k + 1, a, acc, x, h => by
    rcases scan_sound Q hg k (a + step) (g a acc) x h with h1 | h1
    · exact hg a acc x h1
    · exact Or.inr h1
end

/-- One optional result per index, consed onto the accumulator. -/
@[inline] def consOpt {β : Type} (o : Option β) (acc : List β) : List β :=
  match o with
  | some p => p :: acc
  | none => acc

lemma consOpt_mono {β : Type} (o : Option β) (acc : List β) (x : β) (h : x ∈ acc) : x ∈ consOpt o acc := by
  unfold consOpt; split <;> simp [h]

lemma consOpt_mem {β : Type} {o : Option β} {x : β} (h : o = some x) (acc : List β) : x ∈ consOpt o acc := by
  unfold consOpt; rw [h]; simp

lemma consOpt_sound {β : Type} (o : Option β) (acc : List β) (x : β) (h : x ∈ consOpt o acc) :
    x ∈ acc ∨ o = some x := by
  unfold consOpt at h
  rcases o with _ | p
  · exact Or.inl h
  · rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr rfl
    · exact Or.inl h

/-- Fold over a list with the same lemmas. -/
lemma foldl_mono {β : Type} (G : ℕ → List β → List β) (hg : ∀ a acc x, x ∈ acc → x ∈ G a acc) :
    ∀ (L : List ℕ) acc x, x ∈ acc → x ∈ L.foldl (fun acc t => G t acc) acc
  | [], _, _, h => h
  | t :: L, acc, x, h => foldl_mono G hg L (G t acc) x (hg t acc x h)

lemma foldl_mem {β : Type} (G : ℕ → List β → List β) (hg : ∀ a acc x, x ∈ acc → x ∈ G a acc) :
    ∀ (L : List ℕ) acc x t, t ∈ L → (∀ acc', x ∈ G t acc') → x ∈ L.foldl (fun acc t => G t acc) acc
  | [], _, _, _, ht, _ => by simp at ht
  | s :: L, acc, x, t, ht, hx => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ht with rfl | ht
    · exact foldl_mono G hg L _ x (hx acc)
    · exact foldl_mem G hg L _ x t ht hx

lemma foldl_sound {β : Type} (G : ℕ → List β → List β) (Q : β → Prop)
    (hg : ∀ a acc x, x ∈ G a acc → x ∈ acc ∨ Q x) :
    ∀ (L : List ℕ) acc x, x ∈ L.foldl (fun acc t => G t acc) acc → x ∈ acc ∨ Q x
  | [], _, _, h => Or.inl h
  | t :: L, acc, x, h => by
    rcases foldl_sound G Q hg L (G t acc) x h with h1 | h1
    · exact hg t acc x h1
    · exact Or.inr h1

end Ta7N
