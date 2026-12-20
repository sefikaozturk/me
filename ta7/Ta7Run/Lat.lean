import Ta7M.LatticeT
import Ta7M.Divisors
import Ta7M.Gens
import Ta7M.SignChoice
open Ta7P

def Rz : ℤ := 2919534756
def jl (c1 c2 : Ta7.E) (g : ℤ × ℤ) : Ta7.E := ⟨g.1 * c1.x + g.2 * c2.x, g.1 * c1.y + g.2 * c2.y⟩

def main (args : List String) : IO Unit := do
  match args with
  | [vs, ds] =>
    let v := vs.toNat!
    let t0 ← IO.monoMsNow
    let mut nlat := 0
    let mut acc := 0
    let mut npts := 0
    for Δ in List.range' 1 ds.toNat! do
      let u := v - Δ
      if Nat.gcd u v = 1 then
        let Hs := divisorsOfH (3 * (v ^ 3 - u ^ 3)) (3 :: (factorList Δ ++ factorList (v ^ 2 + v * u + u ^ 2)))
        for αs in Ta7E.gens v do
          for βs in Ta7E.gens u do
            for H in Hs do
              let α := Ta7E.toCore αs
              let β := Ta7E.toCore (Ta7E.E.ofInt (Ta7E.sgnOf (u : ℤ) (v : ℤ) αs βs) * βs)
              let uz : ℤ := u; let vz : ℤ := v; let Hz : ℤ := H
              let D := 3 * (vz ^ 3 - uz ^ 3)
              let c1 := Ta7.Je uz vz α β ⟨1, 0⟩
              let c2 := Ta7.Je uz vz α β ⟨0, 1⟩
              let okp := Ta7.latticeAllT c1.x c2.x c1.y c2.y D Hz (6 * vz * Rz) (fun g => (jl c1 c2 g).x % 7 != 3)
              nlat := nlat + 1
              if okp then acc := acc + 1
              if ds.toNat! < 0 then npts := npts + 1
    let t1 ← IO.monoMsNow
    IO.println s!"lattices {nlat} ok {acc} points {npts} in {t1 - t0} ms"
  | _ => IO.println "usage"
