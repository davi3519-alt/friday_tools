"use strict";

const qrInput = document.querySelector("#qr-input");
const qrCanvas = document.querySelector("#qr-canvas");
const qrDownload = document.querySelector("#qr-download");
const qrStatus = document.querySelector("#qr-status");
const qrContext = qrCanvas.getContext("2d");
const qrCanvasSize = qrCanvas.width;

const photoInput = document.querySelector("#photo-input");
const photoCanvas = document.querySelector("#photo-canvas");
const photoContext = photoCanvas.getContext("2d");
const photoDownload = document.querySelector("#photo-download");
const photoStatus = document.querySelector("#photo-status");
const photoEmpty = document.querySelector("#photo-empty");
const zoomSlider = document.querySelector("#zoom-slider");
const zoomValue = document.querySelector("#zoom-value");
const verticalSlider = document.querySelector("#vertical-slider");
const verticalValue = document.querySelector("#vertical-value");

const pdfCompressFileInput = document.querySelector("#pdf-compress-file");
const pdfQualitySlider = document.querySelector("#pdf-quality");
const pdfQualityValue = document.querySelector("#pdf-quality-value");
const pdfCompressStart = document.querySelector("#pdf-compress-start");
const pdfCompressStatus = document.querySelector("#pdf-compress-status");
const pdfCompressResult = document.querySelector("#pdf-compress-result");
const pdfCompressDownload = document.querySelector("#pdf-compress-download");
const pdfOriginalSize = document.querySelector("#pdf-original-size");
const pdfCompressedSize = document.querySelector("#pdf-compressed-size");
const pdfSaving = document.querySelector("#pdf-saving");

const pdfMergeFileInput = document.querySelector("#pdf-merge-files-input");
const pdfMergeList = document.querySelector("#pdf-merge-list");
const pdfMergeEmpty = document.querySelector("#pdf-merge-empty");
const pdfMergeCount = document.querySelector("#pdf-merge-count");
const pdfMergeStart = document.querySelector("#pdf-merge-start");
const pdfMergeStatus = document.querySelector("#pdf-merge-status");
const pdfMergeResult = document.querySelector("#pdf-merge-result");
const pdfMergeSummary = document.querySelector("#pdf-merge-summary");
const pdfMergeDownload = document.querySelector("#pdf-merge-download");

const pdfSplitFileInput = document.querySelector("#pdf-split-file");
const pdfSplitInfo = document.querySelector("#pdf-split-info");
const pdfSplitRangeInput = document.querySelector("#pdf-split-range");
const pdfSplitStart = document.querySelector("#pdf-split-start");
const pdfSplitStatus = document.querySelector("#pdf-split-status");
const pdfSplitResult = document.querySelector("#pdf-split-result");
const pdfSplitSummary = document.querySelector("#pdf-split-summary");
const pdfSplitDownload = document.querySelector("#pdf-split-download");

let sourcePhoto = null;
let photoObjectUrl = null;
let selectedCompressionFile = null;
let compressedPdfBlob = null;
let selectedMergeFiles = [];
let mergedPdfBlob = null;
let selectedSplitBytes = null;
let splitTotalPages = 0;
let splitPdfBlob = null;
let splitOutputFilename = "split.pdf";

const pdfWorkerUrl = "https://cdnjs.cloudflare.com/ajax/libs/pdf.js/3.11.174/pdf.worker.min.js";
if (window.pdfjsLib) {
  window.pdfjsLib.GlobalWorkerOptions.workerSrc = pdfWorkerUrl;
}

function setStatus(element, message, isError) {
  if (!element) return;
  element.textContent = message;
  element.classList.toggle("is-error", Boolean(isError));
}

function addBits(bits, value, length) {
  for (let bit = length - 1; bit >= 0; bit -= 1) {
    bits.push((value >>> bit) & 1);
  }
}

function multiplyInQrField(left, right) {
  let product = 0;
  while (right > 0) {
    if (right & 1) product ^= left;
    left <<= 1;
    if (left & 0x100) left ^= 0x11D;
    right >>>= 1;
  }
  return product;
}

function makeErrorCorrectionDivisor(degree) {
  const result = Array(degree).fill(0);
  result[degree - 1] = 1;
  let root = 1;
  for (let i = 0; i < degree; i += 1) {
    for (let j = 0; j < degree; j += 1) {
      result[j] = multiplyInQrField(result[j], root);
      if (j + 1 < degree) result[j] ^= result[j + 1];
    }
    root = multiplyInQrField(root, 2);
  }
  return result;
}

function makeErrorCorrectionRemainder(data, divisor) {
  const result = Array(divisor.length).fill(0);
  for (const byte of data) {
    const factor = byte ^ result[0];
    result.shift();
    result.push(0);
    for (let i = 0; i < result.length; i += 1) {
      result[i] ^= multiplyInQrField(divisor[i], factor);
    }
  }
  return result;
}

function makeOfflineQrMatrix(text) {
  const data = Array.from(new TextEncoder().encode(text));
  const dataCodewordCounts = [0, 19, 34, 55, 80, 108];
  const errorCodewordCounts = [0, 7, 10, 15, 20, 26];
  let version = 1;

  while (
    version < dataCodewordCounts.length &&
    12 + data.length * 8 > dataCodewordCounts[version] * 8
  ) {
    version += 1;
  }
  if (version >= dataCodewordCounts.length) {
    throw new Error("離線模式最多支援 106 個 UTF-8 位元組，請縮短輸入內容。");
  }

  const dataCapacity = dataCodewordCounts[version] * 8;
  const bits = [];
  addBits(bits, 0b0100, 4);
  addBits(bits, data.length, 8);
  for (const byte of data) addBits(bits, byte, 8);
  addBits(bits, 0, Math.min(4, dataCapacity - bits.length));
  while (bits.length % 8 !== 0) bits.push(0);

  const dataCodewords = [];
  for (let i = 0; i < bits.length; i += 8) {
    dataCodewords.push(bits.slice(i, i + 8).reduce((value, bit) => (value << 1) | bit, 0));
  }
  for (let pad = 0; dataCodewords.length < dataCodewordCounts[version]; pad += 1) {
    dataCodewords.push(pad % 2 === 0 ? 0xEC : 0x11);
  }

  const divisor = makeErrorCorrectionDivisor(errorCodewordCounts[version]);
  const codewords = dataCodewords.concat(makeErrorCorrectionRemainder(dataCodewords, divisor));
  const size = version * 4 + 17;
  const modules = Array.from({ length: size }, () => Array(size).fill(null));

  function setFunctionModule(x, y, isDark) {
    modules[y][x] = isDark;
  }

  function drawFinder(cx, cy) {
    for (let dy = -4; dy <= 4; dy += 1) {
      for (let dx = -4; dx <= 4; dx += 1) {
        const x = cx + dx;
        const y = cy + dy;
        if (x < 0 || y < 0 || x >= size || y >= size) continue;
        const distance = Math.max(Math.abs(dx), Math.abs(dy));
        setFunctionModule(x, y, distance !== 2 && distance !== 4);
      }
    }
  }

  drawFinder(3, 3);
  drawFinder(size - 4, 3);
  drawFinder(3, size - 4);

  for (let i = 8; i < size - 8; i += 1) {
    if (modules[6][i] === null) setFunctionModule(i, 6, i % 2 === 0);
    if (modules[i][6] === null) setFunctionModule(6, i, i % 2 === 0);
  }

  const alignmentPositions = [[], [], [6, 18], [6, 22], [6, 26], [6, 30]];
  for (const cy of alignmentPositions[version]) {
    for (const cx of alignmentPositions[version]) {
      if (modules[cy][cx] !== null) continue;
      for (let dy = -2; dy <= 2; dy += 1) {
        for (let dx = -2; dx <= 2; dx += 1) {
          setFunctionModule(cx + dx, cy + dy, Math.max(Math.abs(dx), Math.abs(dy)) !== 1);
        }
      }
    }
  }

  function drawFormatBits(mask) {
    const formatData = (0b01 << 3) | mask;
    let remainder = formatData << 10;
    for (let bit = 14; bit >= 10; bit -= 1) {
      if (((remainder >>> bit) & 1) !== 0) remainder ^= 0x537 << (bit - 10);
    }
    const formatBits = ((formatData << 10) | remainder) ^ 0x5412;
    const formatBit = (index) => ((formatBits >>> index) & 1) !== 0;

    for (let i = 0; i <= 5; i += 1) setFunctionModule(8, i, formatBit(i));
    setFunctionModule(8, 7, formatBit(6));
    setFunctionModule(8, 8, formatBit(7));
    setFunctionModule(7, 8, formatBit(8));
    for (let i = 9; i < 15; i += 1) setFunctionModule(14 - i, 8, formatBit(i));
    for (let i = 0; i < 8; i += 1) setFunctionModule(size - 1 - i, 8, formatBit(i));
    for (let i = 8; i < 15; i += 1) setFunctionModule(8, size - 15 + i, formatBit(i));
    setFunctionModule(8, size - 8, true);
  }

  drawFormatBits(0);
  let bitIndex = 0;
  for (let right = size - 1; right >= 1; right -= 2) {
    if (right === 6) right = 5;
    const upward = ((right + 1) & 2) === 0;
    for (let vertical = 0; vertical < size; vertical += 1) {
      const y = upward ? size - 1 - vertical : vertical;
      for (let offset = 0; offset < 2; offset += 1) {
        const x = right - offset;
        if (modules[y][x] !== null) continue;
        const codewordBit = bitIndex < codewords.length * 8
          ? ((codewords[bitIndex >>> 3] >>> (7 - (bitIndex & 7))) & 1) !== 0
          : false;
        bitIndex += 1;
        setFunctionModule(x, y, codewordBit !== ((x + y) % 2 === 0));
      }
    }
  }

  return modules.map((row) => row.map(Boolean));
}

function makeQrMatrix(text) {
  if (typeof window.QRCode === "function") {
    try {
      const holder = document.createElement("div");
      const qr = new window.QRCode(holder, {
        text,
        width: 256,
        height: 256,
        correctLevel: window.QRCode.CorrectLevel.L,
      });
      const model = qr._oQRCode;
      if (model && typeof model.getModuleCount === "function" && typeof model.isDark === "function") {
        const count = model.getModuleCount();
        return Array.from({ length: count }, (_, row) =>
          Array.from({ length: count }, (_, column) => model.isDark(row, column))
        );
      }
    } catch (error) {
      return makeOfflineQrMatrix(text);
    }
  }
  return makeOfflineQrMatrix(text);
}

function normalizeQrPayload(rawText) {
  const trimmed = rawText.trim();
  if (!trimmed) return "";
  if (!/^https?:\/\//i.test(trimmed) && /^[^\s]+\.[^\s]+$/.test(trimmed)) {
    return `https://${trimmed}`;
  }
  return trimmed;
}

function drawQr() {
  const text = normalizeQrPayload(qrInput.value);
  qrContext.fillStyle = "#FFFFFF";
  qrContext.fillRect(0, 0, qrCanvasSize, qrCanvasSize);
  qrDownload.disabled = true;

  if (!text) {
    setStatus(qrStatus, "請輸入網址或文字", true);
    return;
  }

  try {
    const matrix = makeQrMatrix(text);
    const moduleCount = matrix.length;
    const quietZone = 4;
    const moduleSize = Math.floor(qrCanvasSize / (moduleCount + quietZone * 2));
    const contentSize = moduleSize * (moduleCount + quietZone * 2);
    const offset = Math.floor((qrCanvasSize - contentSize) / 2) + moduleSize * quietZone;
    qrContext.fillStyle = "#000000";
    for (let row = 0; row < moduleCount; row += 1) {
      for (let column = 0; column < moduleCount; column += 1) {
        if (matrix[row][column]) {
          qrContext.fillRect(
            offset + column * moduleSize,
            offset + row * moduleSize,
            moduleSize,
            moduleSize
          );
        }
      }
    }
    qrDownload.disabled = false;
    setStatus(qrStatus, "已即時更新", false);
  } catch (error) {
    setStatus(qrStatus, error.message || "無法產生 QR Code", true);
  }
}

function triggerDownload(blob, filename) {
  const downloadUrl = URL.createObjectURL(blob);
  const link = document.createElement("a");
  link.href = downloadUrl;
  link.download = filename;
  document.body.append(link);
  link.click();
  link.remove();
  window.setTimeout(() => URL.revokeObjectURL(downloadUrl), 1000);
}

function downloadCanvas(canvas, filename, mimeType, statusElement, quality) {
  canvas.toBlob((blob) => {
    if (!blob) {
      setStatus(statusElement, "瀏覽器無法建立下載檔案，請再試一次。", true);
      return;
    }
    triggerDownload(blob, filename);
  }, mimeType, quality);
}

function formatPdfFileSize(bytes) {
  const kilobytes = bytes / 1024;
  return kilobytes < 1024
    ? `${kilobytes.toFixed(1)} KB`
    : `${(kilobytes / 1024).toFixed(2)} MB`;
}

function requirePdfLibraries() {
  if (!window.PDFLib) {
    throw new Error("PDF 套件載入失敗，請確認網路連線後重新整理頁面。");
  }
}

function resetCompressionResult() {
  compressedPdfBlob = null;
  pdfCompressResult.hidden = true;
  pdfCompressDownload.disabled = true;
}

function resetMergeResult() {
  mergedPdfBlob = null;
  pdfMergeResult.hidden = true;
  pdfMergeDownload.disabled = true;
}

function resetSplitResult() {
  splitPdfBlob = null;
  pdfSplitResult.hidden = true;
  pdfSplitDownload.disabled = true;
}

function canvasToJpegBlob(canvas, quality) {
  return new Promise((resolve, reject) => {
    canvas.toBlob((blob) => {
      if (blob) {
        resolve(blob);
      } else {
        reject(new Error("無法將頁面轉成 JPEG，請更換 PDF 或降低解析度。"));
      }
    }, "image/jpeg", quality);
  });
}

async function recompressEmbeddedJpeg(jpegBytes, quality) {
  const blob = new Blob([jpegBytes], { type: "image/jpeg" });
  const bitmap = await createImageBitmap(blob);
  const canvas = document.createElement("canvas");
  canvas.width = bitmap.width;
  canvas.height = bitmap.height;
  const ctx = canvas.getContext("2d");
  if (!ctx) {
    bitmap.close();
    return jpegBytes;
  }
  ctx.drawImage(bitmap, 0, 0);
  bitmap.close();

  const compressedBlob = await canvasToJpegBlob(canvas, quality);
  canvas.width = 0;
  canvas.height = 0;
  const newBytes = new Uint8Array(await compressedBlob.arrayBuffer());
  return newBytes.length < jpegBytes.length ? newBytes : jpegBytes;
}

async function objectLevelCompressPdf(sourceBuffer, quality) {
  const { PDFDocument, PDFName, PDFRawStream } = window.PDFLib;
  const pdfDoc = await PDFDocument.load(sourceBuffer, { ignoreEncryption: true });
  let recompressedImages = 0;

  for (const [, obj] of pdfDoc.context.enumerateIndirectObjects()) {
    if (!(obj instanceof PDFRawStream)) continue;
    const subtype = obj.dict.get(PDFName.of("Subtype"));
    const filter = obj.dict.get(PDFName.of("Filter"));
    if (subtype === PDFName.of("Image") && filter === PDFName.of("DCTDecode")) {
      try {
        const optimized = await recompressEmbeddedJpeg(obj.contents, quality);
        if (optimized.length < obj.contents.length) {
          obj.contents = optimized;
          obj.dict.set(PDFName.of("Length"), pdfDoc.context.obj(optimized.length));
          recompressedImages += 1;
        }
      } catch (_) {
        // 略過特殊色彩空間圖片（如 CMYK），維持原物件確保不損壞
      }
    }
  }

  const savedBytes = await pdfDoc.save({ useObjectStreams: true });
  return { bytes: savedBytes, pageCount: pdfDoc.getPageCount(), recompressedImages };
}

async function rasterFallbackCompressPdf(sourceBytes, quality) {
  if (!window.pdfjsLib) return null;
  let loadingTask = null;
  const canvas = document.createElement("canvas");
  const context = canvas.getContext("2d");
  if (!context) return null;

  try {
    loadingTask = window.pdfjsLib.getDocument({ data: sourceBytes });
    const pdfDocument = await loadingTask.promise;
    const outputDocument = await window.PDFLib.PDFDocument.create();
    const pageScale = 2.0;

    for (let pageNumber = 1; pageNumber <= pdfDocument.numPages; pageNumber += 1) {
      setStatus(
        pdfCompressStatus,
        `正在最佳化非標準圖片層（第 ${pageNumber} / ${pdfDocument.numPages} 頁）…`,
        false
      );
      const sourcePage = await pdfDocument.getPage(pageNumber);
      const viewport = sourcePage.getViewport({ scale: pageScale });
      canvas.width = Math.ceil(viewport.width);
      canvas.height = Math.ceil(viewport.height);
      await sourcePage.render({ canvasContext: context, viewport }).promise;

      const jpegBlob = await canvasToJpegBlob(canvas, quality);
      const jpegBytes = new Uint8Array(await jpegBlob.arrayBuffer());
      const embeddedImage = await outputDocument.embedJpg(jpegBytes);
      const pageWidth = viewport.width / pageScale;
      const pageHeight = viewport.height / pageScale;
      const outputPage = outputDocument.addPage([pageWidth, pageHeight]);
      outputPage.drawImage(embeddedImage, {
        x: 0,
        y: 0,
        width: pageWidth,
        height: pageHeight,
      });
      sourcePage.cleanup();
      canvas.width = 0;
      canvas.height = 0;
    }

    const bytes = await outputDocument.save({ useObjectStreams: true });
    return { bytes, pageCount: pdfDocument.numPages };
  } finally {
    canvas.width = 0;
    canvas.height = 0;
    if (loadingTask) {
      try {
        await loadingTask.destroy();
      } catch (_) {}
    }
  }
}

async function compressPdf() {
  if (!selectedCompressionFile) return;
  const sourceFile = selectedCompressionFile;
  const quality = Number(pdfQualitySlider.value) / 100;

  pdfCompressStart.disabled = true;
  pdfCompressFileInput.disabled = true;
  pdfQualitySlider.disabled = true;
  resetCompressionResult();

  try {
    requirePdfLibraries();
    setStatus(pdfCompressStatus, "正在分析 PDF 物件與圖片層…", false);
    const sourceBuffer = await sourceFile.arrayBuffer();

    // 第一階段：對齊 PyMuPDF 邏輯，保留向量文字並單獨重壓縮內嵌圖片
    const objectResult = await objectLevelCompressPdf(sourceBuffer, quality);
    let finalBytes = objectResult.bytes;
    let modeLabel = "保留向量文字無損壓縮";

    // 若檔案為無損掃描圖導致第一階段縮減幅度小於 5%，自動嘗試 2.0x 高清光柵化並擇優
    const objectSavedRatio = 1 - finalBytes.length / sourceFile.size;
    if (objectSavedRatio < 0.05 && window.pdfjsLib) {
      const rasterResult = await rasterFallbackCompressPdf(new Uint8Array(sourceBuffer), quality);
      if (rasterResult && rasterResult.bytes.length < finalBytes.length) {
        finalBytes = rasterResult.bytes;
        modeLabel = "高解析影像重編碼壓縮";
      }
    }

    compressedPdfBlob = new Blob([finalBytes], { type: "application/pdf" });
    pdfOriginalSize.textContent = formatPdfFileSize(sourceFile.size);
    pdfCompressedSize.textContent = formatPdfFileSize(compressedPdfBlob.size);
    const savedRatio = (1 - compressedPdfBlob.size / sourceFile.size) * 100;
    pdfSaving.textContent = savedRatio >= 0
      ? `節省 ${savedRatio.toFixed(1)}%（${formatPdfFileSize(sourceFile.size - compressedPdfBlob.size)}）｜${modeLabel}`
      : `已達最佳壓縮狀態（原始檔案已高度最佳化）`;
    pdfCompressResult.hidden = false;
    pdfCompressDownload.disabled = false;
    setStatus(pdfCompressStatus, `壓縮完成：共 ${objectResult.pageCount} 頁`, false);
  } catch (error) {
    setStatus(pdfCompressStatus, `壓縮失敗：${error.message || error}`, true);
  } finally {
    pdfCompressFileInput.disabled = false;
    pdfQualitySlider.disabled = false;
    pdfCompressStart.disabled = !selectedCompressionFile;
  }
}

function renderMergeFileList() {
  pdfMergeList.replaceChildren();
  selectedMergeFiles.forEach((file) => {
    const item = document.createElement("li");
    const name = document.createElement("span");
    name.className = "pdf-file-name";
    name.textContent = file.name;
    item.append(name);
    pdfMergeList.append(item);
  });
  pdfMergeCount.textContent = `${selectedMergeFiles.length} 個檔案`;
  pdfMergeEmpty.hidden = selectedMergeFiles.length > 0;
  pdfMergeStart.disabled = selectedMergeFiles.length < 2;
  if (selectedMergeFiles.length < 2) {
    setStatus(pdfMergeStatus, "請選取至少 2 個 PDF", false);
  } else {
    setStatus(pdfMergeStatus, `將依序合併 ${selectedMergeFiles.length} 個檔案`, false);
  }
}

async function mergePdfs() {
  if (selectedMergeFiles.length < 2) return;
  const files = [...selectedMergeFiles];

  pdfMergeStart.disabled = true;
  pdfMergeFileInput.disabled = true;
  resetMergeResult();

  try {
    requirePdfLibraries();
    const { PDFDocument } = window.PDFLib;
    const outputDocument = await PDFDocument.create();
    for (let index = 0; index < files.length; index += 1) {
      setStatus(pdfMergeStatus, `正在讀取第 ${index + 1} / ${files.length} 個檔案…`, false);
      const sourceDocument = await PDFDocument.load(await files[index].arrayBuffer(), {
        ignoreEncryption: true,
      });
      const copiedPages = await outputDocument.copyPages(
        sourceDocument,
        sourceDocument.getPageIndices()
      );
      copiedPages.forEach((page) => outputDocument.addPage(page));
    }

    const outputBytes = await outputDocument.save({ useObjectStreams: true });
    mergedPdfBlob = new Blob([outputBytes], { type: "application/pdf" });
    pdfMergeSummary.textContent =
      `已合併 ${files.length} 個檔案、${outputDocument.getPageCount()} 頁，輸出大小 ${formatPdfFileSize(mergedPdfBlob.size)}。`;
    pdfMergeResult.hidden = false;
    pdfMergeDownload.disabled = false;
    setStatus(pdfMergeStatus, "合併完成", false);
  } catch (error) {
    setStatus(pdfMergeStatus, `合併失敗：${error.message || error}`, true);
  } finally {
    pdfMergeFileInput.disabled = false;
    pdfMergeStart.disabled = selectedMergeFiles.length < 2;
  }
}

function parsePageRanges(rangeStr, totalPages) {
  const selectedIndices = new Set();
  const parts = rangeStr.split(",");

  for (const rawPart of parts) {
    const part = rawPart.trim();
    if (!part) continue;
    if (part.includes("-")) {
      const bounds = part.split("-");
      if (bounds.length !== 2) throw new Error(`頁碼區間格式錯誤：「${part}」`);
      const start = Number(bounds[0].trim());
      const end = Number(bounds[1].trim());
      if (!Number.isInteger(start) || !Number.isInteger(end) || start > end) {
        throw new Error(`無效的頁碼區間：「${part}」`);
      }
      for (let page = start; page <= end; page += 1) {
        if (page >= 1 && page <= totalPages) selectedIndices.add(page - 1);
      }
    } else {
      const pageNum = Number(part);
      if (!Number.isInteger(pageNum)) {
        throw new Error(`無效的頁碼數字：「${part}」`);
      }
      if (pageNum >= 1 && pageNum <= totalPages) selectedIndices.add(pageNum - 1);
    }
  }

  return Array.from(selectedIndices).sort((a, b) => a - b);
}

async function splitPdf() {
  if (!selectedSplitBytes || !pdfSplitRangeInput) return;
  const rangeText = pdfSplitRangeInput.value.trim();
  if (!rangeText) {
    setStatus(pdfSplitStatus, "請先輸入要擷取的頁碼範圍（例如 1-3, 5）", true);
    return;
  }

  pdfSplitStart.disabled = true;
  pdfSplitFileInput.disabled = true;
  pdfSplitRangeInput.disabled = true;
  resetSplitResult();

  try {
    requirePdfLibraries();
    const indices = parsePageRanges(rangeText, splitTotalPages);
    if (indices.length === 0) {
      throw new Error(`輸入的頁碼超出範圍（有效範圍：1 – ${splitTotalPages}）。`);
    }

    setStatus(pdfSplitStatus, "正在拆分指定頁面…", false);
    const { PDFDocument } = window.PDFLib;
    const sourceDoc = await PDFDocument.load(selectedSplitBytes, { ignoreEncryption: true });
    const outputDoc = await PDFDocument.create();
    const copiedPages = await outputDoc.copyPages(sourceDoc, indices);
    copiedPages.forEach((page) => outputDoc.addPage(page));

    const outputBytes = await outputDoc.save({ useObjectStreams: true });
    splitPdfBlob = new Blob([outputBytes], { type: "application/pdf" });
    pdfSplitSummary.textContent =
      `已成功擷取 ${indices.length} 頁，輸出大小 ${formatPdfFileSize(splitPdfBlob.size)}。`;
    pdfSplitResult.hidden = false;
    pdfSplitDownload.disabled = false;
    setStatus(pdfSplitStatus, "拆分完成", false);
  } catch (error) {
    setStatus(pdfSplitStatus, error.message || "PDF 拆分失敗", true);
  } finally {
    pdfSplitFileInput.disabled = false;
    pdfSplitRangeInput.disabled = false;
    pdfSplitStart.disabled = false;
  }
}

function renderPhoto() {
  photoContext.fillStyle = "#FFFFFF";
  photoContext.fillRect(0, 0, photoCanvas.width, photoCanvas.height);
  if (!sourcePhoto) return;

  const zoom = Number(zoomSlider.value);
  const verticalOffset = Number(verticalSlider.value) / 100 * photoCanvas.height;
  const baseScale = Math.max(
    photoCanvas.width / sourcePhoto.naturalWidth,
    photoCanvas.height / sourcePhoto.naturalHeight
  );
  const scale = baseScale * zoom;
  const drawWidth = sourcePhoto.naturalWidth * scale;
  const drawHeight = sourcePhoto.naturalHeight * scale;
  const x = (photoCanvas.width - drawWidth) / 2;
  const y = (photoCanvas.height - drawHeight) / 2 + verticalOffset;
  photoContext.drawImage(sourcePhoto, x, y, drawWidth, drawHeight);
}

document.querySelectorAll(".tool-tab").forEach((tab) => {
  tab.addEventListener("click", () => {
    document.querySelectorAll(".tool-tab").forEach((item) => {
      const isSelected = item === tab;
      item.classList.toggle("is-active", isSelected);
      item.setAttribute("aria-selected", String(isSelected));
      item.tabIndex = isSelected ? 0 : -1;
    });
    document.querySelectorAll(".tool-panel").forEach((panel) => {
      panel.hidden = panel.id !== tab.dataset.panel;
    });
  });
});

document.querySelectorAll(".tool-tab").forEach((tab, index, tabs) => {
  tab.addEventListener("keydown", (event) => {
    if (event.key !== "ArrowLeft" && event.key !== "ArrowRight") return;
    event.preventDefault();
    const direction = event.key === "ArrowRight" ? 1 : -1;
    tabs[(index + direction + tabs.length) % tabs.length].focus();
    tabs[(index + direction + tabs.length) % tabs.length].click();
  });
});

qrInput.addEventListener("input", drawQr);
qrDownload.addEventListener("click", () => {
  downloadCanvas(qrCanvas, "qrcode.png", "image/png", qrStatus);
});

photoInput.addEventListener("change", () => {
  const file = photoInput.files && photoInput.files[0];
  if (photoObjectUrl) URL.revokeObjectURL(photoObjectUrl);
  photoObjectUrl = null;
  sourcePhoto = null;
  photoDownload.disabled = true;
  zoomSlider.disabled = true;
  verticalSlider.disabled = true;
  photoEmpty.hidden = false;

  if (!file) {
    renderPhoto();
    setStatus(photoStatus, "請先選擇一張照片", false);
    return;
  }
  if (!file.type.startsWith("image/")) {
    renderPhoto();
    setStatus(photoStatus, "請選擇有效的圖片檔案。", true);
    return;
  }

  const image = new Image();
  photoObjectUrl = URL.createObjectURL(file);
  image.onload = () => {
    sourcePhoto = image;
    photoEmpty.hidden = true;
    zoomSlider.disabled = false;
    verticalSlider.disabled = false;
    photoDownload.disabled = false;
    renderPhoto();
    setStatus(photoStatus, `${image.naturalWidth} × ${image.naturalHeight} px，已載入`, false);
  };
  image.onerror = () => {
    URL.revokeObjectURL(photoObjectUrl);
    photoObjectUrl = null;
    renderPhoto();
    setStatus(photoStatus, "無法讀取此圖片，請選擇其他檔案。", true);
  };
  image.src = photoObjectUrl;
});

zoomSlider.addEventListener("input", () => {
  zoomValue.value = `${Number(zoomSlider.value).toFixed(2)}×`;
  renderPhoto();
});

verticalSlider.addEventListener("input", () => {
  verticalValue.value = `${Number(verticalSlider.value)}%`;
  renderPhoto();
});

photoDownload.addEventListener("click", () => {
  if (sourcePhoto) {
    downloadCanvas(photoCanvas, "id-photo-700x900.jpg", "image/jpeg", photoStatus, 0.94);
  }
});

pdfCompressFileInput.addEventListener("change", () => {
  selectedCompressionFile = pdfCompressFileInput.files[0] || null;
  resetCompressionResult();
  pdfCompressStart.disabled = !selectedCompressionFile;
  setStatus(
    pdfCompressStatus,
    selectedCompressionFile
      ? `已選擇 ${selectedCompressionFile.name}`
      : "請先選擇 PDF 檔案",
    false
  );
});

pdfQualitySlider.addEventListener("input", () => {
  pdfQualityValue.value = `${pdfQualitySlider.value}%`;
  resetCompressionResult();
});

pdfCompressStart.addEventListener("click", compressPdf);
pdfCompressDownload.addEventListener("click", () => {
  if (compressedPdfBlob) {
    triggerDownload(compressedPdfBlob, "compressed.pdf");
  }
});

pdfMergeFileInput.addEventListener("change", () => {
  selectedMergeFiles = Array.from(pdfMergeFileInput.files || []);
  resetMergeResult();
  renderMergeFileList();
});

pdfMergeStart.addEventListener("click", mergePdfs);
pdfMergeDownload.addEventListener("click", () => {
  if (mergedPdfBlob) triggerDownload(mergedPdfBlob, "merged.pdf");
});

if (pdfSplitFileInput) {
  pdfSplitFileInput.addEventListener("change", async () => {
    const file = pdfSplitFileInput.files && pdfSplitFileInput.files[0];
    selectedSplitBytes = null;
    splitTotalPages = 0;
    resetSplitResult();
    pdfSplitRangeInput.disabled = true;
    pdfSplitStart.disabled = true;

    if (!file) {
      pdfSplitInfo.textContent = "尚未載入檔案（載入後顯示總頁數）。";
      setStatus(pdfSplitStatus, "請先選擇 PDF 檔案", false);
      return;
    }

    try {
      requirePdfLibraries();
      setStatus(pdfSplitStatus, "正在讀取頁數…", false);
      selectedSplitBytes = await file.arrayBuffer();
      const doc = await window.PDFLib.PDFDocument.load(selectedSplitBytes, {
        ignoreEncryption: true,
      });
      splitTotalPages = doc.getPageCount();
      splitOutputFilename = `${file.name.replace(/\.pdf$/i, "")}_split.pdf`;
      pdfSplitInfo.textContent = `已載入「${file.name}」，共 ${splitTotalPages} 頁。`;
      pdfSplitRangeInput.disabled = false;
      pdfSplitStart.disabled = false;
      setStatus(pdfSplitStatus, `可輸入 1 到 ${splitTotalPages} 之間的頁碼`, false);
    } catch (error) {
      setStatus(pdfSplitStatus, "無法讀取此 PDF，請確認檔案未加密或損壞。", true);
    }
  });

  pdfSplitStart.addEventListener("click", splitPdf);
  pdfSplitDownload.addEventListener("click", () => {
    if (splitPdfBlob) triggerDownload(splitPdfBlob, splitOutputFilename);
  });
}

document.querySelector("#current-year").textContent = String(new Date().getFullYear());
drawQr();
renderPhoto();
