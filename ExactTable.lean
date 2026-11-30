import TableBlock0
import TableBlock1
import TableBlock2
import TableBlock3
import TableBlock4
import TableBlock5
import TableCovered
import TableReported
namespace CubicCertificate
private theorem joinBlocks (l r : List Cert) (hl : l.all exactValid = true)
    (hr : r.all exactValid = true) : (l++r).all exactValid = true := by
  rw [List.all_append,hl,hr]
  rfl

theorem checked : table.all exactValid = true := by
  have c1 := joinBlocks (block0) block1 block0_valid block1_valid
  have c2 := joinBlocks (block0 ++ block1) block2 c1 block2_valid
  have c3 := joinBlocks (block0 ++ block1 ++ block2) block3 c2 block3_valid
  have c4 := joinBlocks (block0 ++ block1 ++ block2 ++ block3) block4 c3 block4_valid
  have c5 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4) block5 c4 block5_valid
  have c6 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5) block6 c5 block6_valid
  have c7 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6) block7 c6 block7_valid
  have c8 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7) block8 c7 block8_valid
  have c9 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8) block9 c8 block9_valid
  have c10 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9) block10 c9 block10_valid
  have c11 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10) block11 c10 block11_valid
  have c12 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11) block12 c11 block12_valid
  have c13 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12) block13 c12 block13_valid
  have c14 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13) block14 c13 block14_valid
  have c15 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14) block15 c14 block15_valid
  have c16 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15) block16 c15 block16_valid
  have c17 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16) block17 c16 block17_valid
  have c18 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17) block18 c17 block18_valid
  have c19 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18) block19 c18 block19_valid
  have c20 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19) block20 c19 block20_valid
  have c21 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20) block21 c20 block21_valid
  have c22 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21) block22 c21 block22_valid
  have c23 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22) block23 c22 block23_valid
  have c24 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23) block24 c23 block24_valid
  have c25 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24) block25 c24 block25_valid
  have c26 := joinBlocks (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25) block26 c25 block26_valid
  exact c26
#print axioms checked
end CubicCertificate
